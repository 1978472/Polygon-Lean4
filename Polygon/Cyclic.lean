import Polygon.Geometry
namespace Polygon
open Real
noncomputable section

def point (R s : ℝ) : Vec := (R*cos (2*s), R*sin (2*s))

theorem step_det (R s a : ℝ) :
    2*det (point R s) (point R (s+a)) = 4*R^2*sin a*cos a := by
  have h := sin_sub (2*(s+a)) (2*s)
  rw [show 2*(s+a)-2*s = 2*a by ring, sin_two_mul] at h
  unfold point det
  dsimp
  linear_combination -2*R^2*h

theorem step_sq (R s a : ℝ) :
    normSq (point R (s+a) - point R s) = (2*R*sin a)^2 := by
  have h := cos_sub (2*(s+a)) (2*s)
  rw [show 2*(s+a)-2*s = 2*a by ring, cos_two_mul, show cos a ^ 2 = 1 - sin a ^ 2 by linarith [sin_sq_add_cos_sq a]] at h
  simp only [normSq,point,Prod.fst_sub,Prod.snd_sub]
  linear_combination R^2*(sin_sq_add_cos_sq (2*(s+a))) +
    R^2*(sin_sq_add_cos_sq (2*s)) + 2*R^2*h

def arcs (R : ℝ) : ℝ → List ℝ → List (ℝ × Vec)
  | _, [] => []
  | s, a::l => (a,point R (s+a)-point R s) :: arcs R (s+a) l

def terms : List ℝ → ℝ
  | [] => 0
  | a::l => sin a*cos a + terms l

theorem arc_end (R s : ℝ) (l : List ℝ) :
    endpoint (point R s - point R 0) (arcs R s l) = point R (s+l.sum)-point R 0 := by
  induction l generalizing s with
  | nil => simp [endpoint,arcs]
  | cons a l ih =>
    simp only [arcs, endpoint,List.sum_cons,← add_assoc]
    rw [show point R s - point R 0 + (point R (s+a)-point R s) =
        point R (s+a)-point R 0 by abel,ih]

theorem arc_fan (R s : ℝ) (l : List ℝ) :
    fan (point R s - point R 0) (arcs R s l) =
      4*R^2*terms l + 2*det (point R 0) (point R s) -
        2*det (point R 0) (point R (s+l.sum)) := by
  induction l generalizing s with
  | nil => simp [fan,arcs,terms]
  | cons a l ih =>
    simp only [arcs,fan,terms,List.sum_cons,← add_assoc]
    rw [show point R s - point R 0 + (point R (s+a)-point R s) =
        point R (s+a)-point R 0 by abel,ih]
    have h := step_det R s a
    simp only [det,Prod.fst_sub,Prod.snd_sub] at *
    linarith

def fits (R : ℝ) : List ℝ → List (ℝ × Vec) → Prop
  | [], [] => True
  | a::l, (b,v)::m => b = a ∧ normSq v = (2*R*sin a)^2 ∧ fits R l m
  | _,_ => False

theorem arc_fits (R s : ℝ) (l : List ℝ) : fits R l (arcs R s l) := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => exact ⟨rfl,step_sq R s a,ih _⟩

theorem ct_sq (R a : ℝ) : ct a * (2*R*sin a)^2 = 4*R^2*sin a*cos a := by
  unfold ct
  by_cases h : sin a = 0
  · simp [h]
  field_simp
  ring

theorem fits_info {R : ℝ} {l : List ℝ} {m : List (ℝ × Vec)} (f : fits R l m)
    (hl : ∀ a ∈ l, 0 < a) :
    (∀ e ∈ m, 0 < e.1) ∧ total m = l.sum ∧ cost m = 4*R^2*terms l := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp [total,cost,terms]
    | cons e m => cases e; contradiction
  | cons a l ih =>
    cases m with
    | nil => contradiction
    | cons e m =>
      obtain ⟨b,v⟩ := e
      obtain ⟨rfl,hv,hf⟩ := f
      obtain ⟨hm,hs,hc⟩ := ih hf (fun i hi => hl i (by simp [hi]))
      refine ⟨?_,by simp [total,hs],?_⟩
      · simp only [List.forall_mem_cons]
        exact ⟨hl _ (by simp),hm⟩
      rw [cost,hv,ct_sq,hc,terms]
      ring

/-- All closed chains with these chord lengths, represented by four times
their signed shoelace area. Last edge is forced by closure. -/
def values (R a c : ℝ) (l : List ℝ) : Set ℝ :=
  {y | ∃ (x : Vec) (m : List (ℝ × Vec)), normSq x = (2*R*sin a)^2 ∧ fits R l m ∧
    normSq (-endpoint x m) = (2*R*sin c)^2 ∧ y = fan x m}

theorem cyclic_max {R a c : ℝ} {l : List ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : ∀ t ∈ l, 0 < t) (sum : a + l.sum + c = π) :
    IsGreatest (values R a c l) (4*R^2*(sin a*cos a + terms l + sin c*cos c)) := by
  constructor
  · have close : point R (a+l.sum+c) = point R 0 := by
      rw [sum]
      simp [point]
    refine ⟨point R a-point R 0,arcs R a l,by simpa using step_sq R 0 a,arc_fits R a l,?_,?_⟩
    · rw [arc_end,neg_sub]
      simpa only [close] using step_sq R (a+l.sum) c
    rw [arc_fan]
    have h := step_det R 0 a
    rw [zero_add] at h
    have k := step_det R (a+l.sum) c
    rw [close] at k
    have swap : det (point R 0) (point R (a+l.sum)) = -det (point R (a+l.sum)) (point R 0) := by
      unfold det
      ring
    rw [swap]
    linarith
  rintro y ⟨x,m,hx,f,hc',rfl⟩
  obtain ⟨hm,hs,he⟩ := fits_info f hl
  have h := closed_bound m x a c hm ha hc (by rw [hs,sum])
  rw [hx,hc',ct_sq,ct_sq,he] at h
  linarith
end
end Polygon

