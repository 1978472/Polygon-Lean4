import Polygon.Simple
import Polygon.Maximal
namespace Polygon
open Real
noncomputable section
variable {ι : Type*} [Fintype ι]

def trail (O : Vec) : Vec → List (ℝ × Vec) → List Edge
  | x, [] => [(O+x,O)]
  | x, (_,v)::m => (O+x,O+(x+v)) :: trail O (x+v) m

def boundary (O x : Vec) (m : List (ℝ × Vec)) : List Edge :=
  (O,O+x)::trail O x m

def shoe (L : List Edge) := (L.map fun e => det e.1 e.2).sum

theorem shoelace (O x : Vec) (m : List (ℝ × Vec)) :
    2*shoe (boundary O x m) = fan x m := by
  induction m generalizing x with
  | nil =>
    simp [boundary,trail,shoe,det,fan]
    ring
  | cons e m ih =>
    obtain ⟨k,v⟩ := e
    have h := ih (x+v)
    simp only [boundary,trail,shoe,List.map_cons,List.sum_cons,fan,det,Prod.fst_add,Prod.snd_add] at *
    linarith

theorem trail_arcs (R s c : ℝ) (l : List ℝ) (hs : s+l.sum+c = π) :
    trail (point R 0) (point R s-point R 0) (arcs R s l) =
      circleEdges R s (l++[c]) := by
  induction l generalizing s with
  | nil =>
    simp only [List.sum_nil,add_zero] at hs
    have close : point R (s+c) = point R 0 := by rw [hs];simp [point]
    simp [trail,arcs,circleEdges,close]
  | cons a l ih =>
    simp only [List.sum_cons,← add_assoc] at hs
    rw [arcs,trail,show point R s-point R 0+(point R (s+a)-point R s) =
      point R (s+a)-point R 0 by abel,ih _ hs]
    simp [circleEdges]

def mirror (x : Vec) : Vec := (x.1,-x.2)
def flipEdges (m : List (ℝ × Vec)) := m.map fun e => (e.1,mirror e.2)

theorem flip_data (x : Vec) (m : List (ℝ × Vec)) :
    sqList (flipEdges m) = sqList m ∧
    endpoint (mirror x) (flipEdges m) = mirror (endpoint x m) ∧
    fan (mirror x) (flipEdges m) = -fan x m := by
  induction m generalizing x with
  | nil => simp [flipEdges,sqList,endpoint,fan]
  | cons e m ih =>
    obtain ⟨k,v⟩ := e
    rw [show flipEdges ((k,v)::m) = (k,mirror v)::flipEdges m by rfl]
    obtain ⟨a,b,c⟩ := ih (x+v)
    refine ⟨congrArg₂ List.cons (show normSq (mirror v) = normSq v by simp [normSq,mirror]) a,?_⟩
    have h : mirror x + mirror v = mirror (x+v) := by ext <;> simp [mirror,add_comm]
    rw [endpoint,endpoint,fan,fan,h,b,c]
    simp [det,mirror]
    ring

/-- Nondegenerate simple closed polygons. Edge intervals include the start
and exclude the end so consecutive edges may meet at their common vertex.
The squared lengths specify the first, intermediate and closing edges.
Area is the absolute shoelace sum divided by two. -/
def polygonAreas (a : ι → ℝ) : Set ℝ :=
  {A | 0 < A ∧ ∃ (i j : ι) (l : List ι) (O x : Vec) (m : List (ℝ × Vec)),
    (i::j::l).Perm Finset.univ.toList ∧ normSq x = a i ^ 2 ∧
    sqList m = l.map (fun k => a k ^ 2) ∧ normSq (-endpoint x m) = a j ^ 2 ∧
    (boundary O x m).Pairwise apart ∧ A = |shoe (boundary O x m)|/2}

def M (a : ι → ℝ) := sSup (polygonAreas a)

theorem upper_simple {a : ι → ℝ} {A : ℝ} (ha : A ∈ polygonAreas a) :
    4*A ∈ allChains a := by
  obtain ⟨_,i,j,l,O,x,m,perm,hx,hm,hj,_,rfl⟩ := ha
  refine ⟨i,j,l,perm,?_⟩
  rcases le_total 0 (shoe (boundary O x m)) with h|h
  · refine ⟨x,m,hx,hm,hj,?_⟩
    rw [abs_of_nonneg h]
    linarith [shoelace O x m]
  obtain ⟨b,c,d⟩ := flip_data x m
  refine ⟨mirror x,flipEdges m,by simpa [mirror,normSq] using hx,b.trans hm,?_,?_⟩
  · rw [c,← hj]
    simp [normSq,mirror]
  rw [d,abs_of_nonpos h]
  linarith [shoelace O x m]

theorem simple_attains [DecidableEq ι] (hn : 3 ≤ Fintype.card ι)
    {R : ℝ} {θ a : ι → ℝ} (hr : 0 < R) (hp : ∀ i, 0 < θ i)
    (hs : ∑ i, θ i = π) (he : ∀ i, a i = 2*R*sin (θ i)) :
    IsGreatest (polygonAreas a) (R^2*∑ i, wt (θ i)) := by
  have hw := total_positive hn hp hs
  have pos : 0 < R^2*∑ i, wt (θ i) := mul_pos (sq_pos_of_pos hr) hw
  constructor
  · have ex : ∃ i j l, (i::j::l) = (Finset.univ : Finset ι).toList := by
      have len : 3 ≤ (Finset.univ : Finset ι).toList.length := by simpa
      generalize (Finset.univ : Finset ι).toList = v at len ⊢
      match v with
      | [] => simp at len
      | [_] => simp at len
      | i::j::l => exact ⟨i,j,l,rfl⟩
    obtain ⟨i,j,l,eq⟩ := ex
    have perm (f : ι → ℝ) : f i+(f j+(l.map f).sum) = ∑ k, f k := by
      simpa [Finset.sum_map_toList] using congrArg (fun v => (List.map f v).sum) eq
    let b := l.map θ
    have sum : θ i + b.sum + θ j = π := by unfold b; linarith [perm θ]
    have close : point R (θ i + b.sum + θ j) = point R 0 := by rw [sum];simp [point]
    let x := point R (θ i)-point R 0
    let m := arcs R (θ i) b
    refine ⟨pos,i,j,l,point R 0,x,m,eq ▸ List.Perm.refl _,?_,?_,?_,?_,?_⟩
    · rw [he]
      simpa [x] using step_sq R 0 (θ i)
    · rw [fit_lengths (arc_fits R (θ i) b)]
      simp [b,List.map_map,Function.comp_def,he]
    · unfold x m
      rw [arc_end,neg_sub,he]
      simpa only [close] using step_sq R (θ i + b.sum) (θ j)
    · have bd : boundary (point R 0) x m = circleEdges R 0 (θ i::(b++[θ j])) := by
        unfold boundary x m
        rw [trail_arcs _ _ _ _ sum]
        simp [circleEdges]
      rw [bd]
      apply circular_simple hr
      · simp only [List.forall_mem_cons,List.mem_append,List.mem_singleton]
        refine ⟨hp i,?_⟩
        intro y hy
        rcases hy with hy|rfl
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
          exact hp k
        exact hp j
      · simp only [List.sum_cons,List.sum_append,List.sum_nil,add_zero];linarith
      · intro _
        have len := congrArg List.length eq
        simp only [List.length_cons,Finset.length_toList,Finset.card_univ] at len
        simp [b]
        omega
    · have terms_eq (v : List ι) : terms (v.map θ) = (v.map (fun k => wt (θ k))).sum := by
        induction v with
        | nil => rfl
        | cons k v ih => simp [terms,ih,wt]
      have h := step_det R 0 (θ i)
      rw [zero_add] at h
      have k := step_det R (θ i+b.sum) (θ j)
      rw [close] at k
      have sw : det (point R 0) (point R (θ i+b.sum)) =
          -det (point R (θ i+b.sum)) (point R 0) := by unfold det;ring
      have e : 2*shoe (boundary (point R 0) x m) = 4*(R^2*∑ k, wt (θ k)) := by
        rw [shoelace,arc_fan,sw,← perm (fun k => wt (θ k)),show terms b = _ from terms_eq l]
        unfold wt
        linarith
      rw [abs_of_pos (by linarith : 0 < shoe (boundary (point R 0) x m))]
      linarith
  intro A hA
  obtain ⟨i,j,l,hl,h⟩ := upper_simple hA
  have e := (chain_best R θ a hp hs he i j l hl).2 h
  linarith

theorem M_eq [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) {a : ι → ℝ}
    (ha : Admissible a) : M a = Mchain a ∧ IsGreatest (polygonAreas a) (M a) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R,θ,hr,hp,hs,he⟩ := arc_existence ha
  have best := simple_attains hn hr hp hs he
  rw [M,best.csSup_eq,chain_formula hn hp hs he]
  exact ⟨rfl,best⟩
end
end Polygon

