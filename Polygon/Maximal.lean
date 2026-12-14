import Polygon.Positive
namespace Polygon
open Real
noncomputable section
variable {ι : Type*} [Fintype ι]

def sqList (m : List (ℝ × Vec)) := m.map fun e => normSq e.2

theorem relabel (R : ℝ) (l : List ℝ) (m : List (ℝ × Vec))
    (h : sqList m = l.map (fun a => (2*R*sin a)^2)) :
    ∃ b, fits R l b ∧ ∀ x, endpoint x b = endpoint x m ∧ fan x b = fan x m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact ⟨[],by trivial,fun _ => ⟨rfl,rfl⟩⟩
    | cons e m => simp [sqList] at h
  | cons a l ih =>
    cases m with
    | nil => simp [sqList] at h
    | cons e m =>
      obtain ⟨k,v⟩ := e
      simp only [sqList,List.map_cons,List.cons.injEq] at h
      obtain ⟨b,f,e⟩ := ih m h.2
      refine ⟨(a,v)::b,⟨rfl,h.1,f⟩,fun x => ?_⟩
      simp only [endpoint,fan,(e (x+v)).1,(e (x+v)).2,and_self]

theorem fit_lengths {R : ℝ} {l : List ℝ} {m : List (ℝ × Vec)}
    (h : fits R l m) : sqList m = l.map (fun a => (2*R*sin a)^2) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons e m => cases e; contradiction
  | cons a l ih =>
    cases m with
    | nil => contradiction
    | cons e m =>
      obtain ⟨b,v⟩ := e
      obtain ⟨rfl,he,ht⟩ := h
      exact congrArg₂ List.cons he (ih ht)

/-- The second index is the closing side. The real tags on the middle
edges never enter the area, endpoint or squared length constraints. -/
def chainSet (a : ι → ℝ) (i j : ι) (l : List ι) : Set ℝ :=
  {y | ∃ (x : Vec) (m : List (ℝ × Vec)), normSq x = (a i)^2 ∧
    sqList m = l.map (fun k => a k ^ 2) ∧ normSq (-endpoint x m) = (a j)^2 ∧
    y = fan x m}

omit [Fintype ι] in
theorem chain_eq (R : ℝ) (θ a : ι → ℝ) (h : ∀ k, a k = 2*R*sin (θ k))
    (i j : ι) (l : List ι) : chainSet a i j l = values R (θ i) (θ j) (l.map θ) := by
  have e : l.map (fun k => a k ^ 2) = (l.map θ).map (fun t => (2*R*sin t)^2) := by
    simp [List.map_map,Function.comp_def,h]
  ext y
  constructor
  · rintro ⟨x,m,hx,hm,hj,rfl⟩
    obtain ⟨b,f,g⟩ := relabel R (l.map θ) m (hm.trans e)
    exact ⟨x,b,by rw [hx,h],f,by rw [(g x).1,hj,h],(g x).2.symm⟩
  rintro ⟨x,m,hx,hm,hj,rfl⟩
  exact ⟨x,m,by rw [hx,h],(fit_lengths hm).trans e.symm,by rw [hj,h],rfl⟩

def allChains (a : ι → ℝ) : Set ℝ :=
  {y | ∃ i j l, (i::j::l).Perm Finset.univ.toList ∧ y ∈ chainSet a i j l}

def Mchain (a : ι → ℝ) := sSup (allChains a) / 4

theorem chain_best (R : ℝ) (θ a : ι → ℝ) (hp : ∀ i, 0 < θ i)
    (hs : ∑ i, θ i = π) (he : ∀ i, a i = 2*R*sin (θ i)) (i j : ι) (l : List ι)
    (hl : (i::j::l).Perm Finset.univ.toList) :
    IsGreatest (chainSet a i j l) (4*R^2*∑ k, wt (θ k)) := by
  have perm (f : ι → ℝ) : f i + (f j + (l.map f).sum) = ∑ k, f k := by
    simpa [Finset.sum_map_toList] using (hl.map f).sum_eq
  have eq : terms (l.map θ) = (l.map (fun k => wt (θ k))).sum := by
    clear hl perm
    induction l with
    | nil => rfl
    | cons k l ih => simp [terms,ih,wt]
  have pos : ∀ t ∈ l.map θ, 0 < t := by
    intro t ht
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact hp k
  rw [chain_eq R θ _ he]
  have e := cyclic_max (R := R) (hp i) (hp j) pos (by linarith [perm θ])
  rw [eq] at e
  rw [← perm (fun k => wt (θ k)),show wt (θ i)+(wt (θ j)+(l.map (fun k => wt (θ k))).sum)
    = sin (θ i)*cos (θ i)+(l.map (fun k => wt (θ k))).sum+sin (θ j)*cos (θ j)
    by unfold wt; ring]
  exact e

theorem chain_formula (hn : 3 ≤ Fintype.card ι) {R : ℝ} {θ a : ι → ℝ}
    (hp : ∀ i, 0 < θ i) (hs : ∑ i, θ i = π) (he : ∀ i, a i = 2*R*sin (θ i)) :
    Mchain a = R^2*∑ i, wt (θ i) := by
  have ex : ∃ i j l, (i::j::l).Perm (Finset.univ : Finset ι).toList := by
    have len : 3 ≤ (Finset.univ : Finset ι).toList.length := by simpa
    generalize (Finset.univ : Finset ι).toList = v at len ⊢
    match v with
    | [] => simp at len
    | [_] => simp at len
    | i::j::l => exact ⟨i,j,l,List.Perm.refl _⟩
  obtain ⟨i,j,l,hl⟩ := ex
  have best : IsGreatest (allChains a) (4*R^2*∑ k, wt (θ k)) := by
    refine ⟨⟨i,j,l,hl,(chain_best R θ a hp hs he i j l hl).1⟩,?_⟩
    rintro y ⟨u,v,m,e,h⟩
    exact (chain_best R θ a hp hs he u v m e).2 h
  rw [Mchain,best.csSup_eq]
  ring
end
end Polygon

