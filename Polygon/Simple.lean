import Polygon.Cyclic
namespace Polygon
open Real
noncomputable section
abbrev Edge := Vec × Vec
def mix (e : Edge) (t : ℝ) : Vec := (1-t) • e.1 + t • e.2
def apart (e f : Edge) := ∀ t u : ℝ, 0 ≤ t → t < 1 → 0 ≤ u → u < 1 → mix e t ≠ mix f u
def height (R a b : ℝ) (v : Vec) :=
  R*cos (b-a) - v.1*cos (a+b) - v.2*sin (a+b)

theorem height_point (R a b c : ℝ) :
    height R a b (point R c) = R*2*sin (c-a)*sin (c-b) := by
  have h := cos_sub_cos (b-a) (2*c-(a+b))
  rw [show (b-a+(2*c-(a+b)))/2 = c-a by ring,
    show (b-a-(2*c-(a+b)))/2 = -(c-b) by ring, sin_neg, cos_sub (2*c)] at h
  unfold height point
  dsimp
  linear_combination R*h

theorem height_mix (R a b : ℝ) (x y : Vec) (t : ℝ) :
    height R a b (mix (x,y) t) =
      (1-t)*height R a b x + t*height R a b y := by
  simp [height,mix]
  ring

theorem circular_apart {R a b c d : ℝ} (hr : 0 < R) (ab : a < b) (bc : b ≤ c)
    (cd : c < d) (lim : d-a ≤ π) (strict : c = b → d-a < π) :
    apart (point R a,point R b) (point R c,point R d) := by
  intro t u _ ht hu hu' eq
  have z := congrArg (height R a b) eq
  rw [height_mix,height_mix,height_point,height_point,height_point,height_point] at z
  simp only [sub_self,sin_zero,mul_zero,zero_mul,add_zero] at z
  have da := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d-a) lim
  have db := sin_pos_of_pos_of_lt_pi (by linarith : 0 < d-b) (by linarith)
  rcases eq_or_lt_of_le bc with e|e
  · subst c
    have h := sin_pos_of_pos_of_lt_pi (by linarith : 0 < d-a) (strict rfl)
    have uz : u = 0 := by
      by_contra hn
      have up := lt_of_le_of_ne hu (Ne.symm hn)
      have pos : 0 < u*(R*2*sin (d-a)*sin (d-b)) := by positivity
      simp only [sub_self,sin_zero,mul_zero,zero_add] at z
      linarith
    subst u
    have ve : point R a = point R b := by
      simp [mix] at eq
      have k : (1-t) • (point R a-point R b) = (0 : Vec) := by
        rw [smul_sub, sub_smul, sub_smul,one_smul,one_smul]
        simp only [sub_smul,one_smul] at eq
        rw [← sub_eq_zero] at eq
        exact by
          rw [show point R a-t • point R a-(point R b-t • point R b) =
            point R a-t • point R a+t • point R b-point R b by abel]
          exact eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp k).resolve_left (sub_pos.mpr ht).ne')
    have sq := step_sq R a (b-a)
    rw [show a+(b-a)=b by ring,ve,sub_self,show normSq 0 = 0 by simp [normSq]] at sq
    have sb := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) (by linarith)
    exact (by positivity : 0 < (2*R*sin (b-a))^2).ne sq
  have ca := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c-a) (by linarith)
  have cb := sin_pos_of_pos_of_lt_pi (sub_pos.mpr e) (by linarith)
  have v : 0 < 1-u := sub_pos.mpr hu'
  have g : 0 < (1-u)*(R*2*sin (c-a)*sin (c-b)) := by positivity
  have l : 0 ≤ u*(R*2*sin (d-a)*sin (d-b)) := by positivity
  linarith

def circleEdges (R : ℝ) : ℝ → List ℝ → List Edge
  | _,[] => []
  | s,a::l => (point R s,point R (s+a)) :: circleEdges R (s+a) l

theorem edge_mem {R s : ℝ} {l : List ℝ} (h : ∀ a ∈ l, 0 < a)
    {e : Edge} (he : e ∈ circleEdges R s l) :
    ∃ c d : ℝ, s ≤ c ∧ c < d ∧ d ≤ s + l.sum ∧
      (s = c → 2 ≤ l.length → d < s+l.sum) ∧ e = (point R c,point R d) := by
  induction l generalizing s with
  | nil => simp [circleEdges] at he
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, 0 < b := fun b hb => h b (by simp [hb])
    have hn := List.sum_nonneg fun b hb => (ht b hb).le
    rw [circleEdges,List.mem_cons] at he
    rw [List.sum_cons]
    rcases he with rfl|he
    · refine ⟨s,s+a,le_rfl,by linarith,by linarith,?_,rfl⟩
      intro _ len
      cases l with
      | nil => simp at len
      | cons b t =>
        have hb := ht b (by simp)
        have hp : 0 ≤ t.sum := List.sum_nonneg fun y hy => (ht y (by simp [hy])).le
        rw [List.sum_cons]
        linarith
    obtain ⟨c,d,hc,hd,hl,_,eq⟩ := ih ht he
    exact ⟨c,d,by linarith,hd,by linarith,fun e _ => by linarith,eq⟩

theorem circular_simple {R s : ℝ} {l : List ℝ} (hr : 0 < R) (h : ∀ a ∈ l, 0 < a)
    (lim : l.sum ≤ π) (strict : l.sum = π → 3 ≤ l.length) :
    (circleEdges R s l).Pairwise apart := by
  induction l generalizing s with
  | nil => simp [circleEdges]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, 0 < b := fun b hb => h b (by simp [hb])
    rw [List.sum_cons] at lim strict
    rw [circleEdges,List.pairwise_cons]
    refine ⟨?_,ih ht (by linarith) (fun e => by linarith)⟩
    intro e he
    obtain ⟨c,d,hc,hd,hl,hs,rfl⟩ := edge_mem ht he
    apply circular_apart hr (by linarith) hc hd (by linarith)
    intro eq
    rcases eq_or_lt_of_le lim with k|k
    · have len := strict k
      simp only [List.length_cons] at len
      linarith [hs eq.symm (by omega)]
    linarith
end
end Polygon
