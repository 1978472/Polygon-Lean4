import Polygon.Inverse
import Polygon.Existence
namespace Polygon
open Real Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem kernel_all {x : Coord ι} (hn : 3 ≤ Fintype.card ι) (hr : 0 < x.1)
    (hp : ∀ i, 0 < x.2 i) (hs : ∑ i, x.2 i = π) :
    ∀ v, jac x v = 0 → v = 0 := by
  have acute (i : ι) (h : x.2 i < π/2) : cos (x.2 i) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hp i,pi_pos],h⟩).ne'
  by_cases all : ∀ i, x.2 i < π/2
  · haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact kernel_regular hr (fun i => acute i (all i))
      (Finset.sum_pos (fun i _ => tan_pos_of_pos_of_lt_pi_div_two (hp i) (all i))
        Finset.univ_nonempty).ne'
  push Not at all
  obtain ⟨j,hj⟩ := all
  let s := Finset.univ.erase j
  have size : 2 ≤ s.card := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have big : s.Nonempty := Finset.card_pos.mp (by omega)
  have sum : x.2 j + ∑ i ∈ s, x.2 i = π :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hs
  have sp : 0 < ∑ i ∈ s, x.2 i := Finset.sum_pos (fun i _ => hp i) big
  have small (i : ι) (ne : i ≠ j) : x.2 i < π/2 := by
    have hi : i ∈ s := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    have b : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]; omega)
    have e := Finset.add_sum_erase s x.2 hi
    have p : 0 < ∑ k ∈ s.erase i, x.2 k := Finset.sum_pos (fun k _ => hp k) b
    linarith
  rcases eq_or_lt_of_le hj with d|d
  · exact kernel_diameter hr j d.symm fun i hi => acute i (small i hi)
  have hcos : ∀ i, cos (x.2 i) ≠ 0 := by
    intro i
    by_cases hi : i = j
    · subst i
      exact (cos_neg_of_pi_div_two_lt_of_lt d (by linarith [pi_pos])).ne
    exact acute i (small i hi)
  apply kernel_regular hr hcos
  have sz : 2 ≤ Fintype.card (↥s) := by simpa using size
  have part (f : ι → ℝ) : ∑ i ∈ s, f i = ∑ i : ↥s, f i :=
    Finset.sum_subtype s (fun _ => Iff.rfl) f
  have sub : (∑ i : ↥s, x.2 i) < π/2 := by rw [← part x.2]; linarith
  have t := (angle_sums (fun i : ↥s => x.2 i) sz (fun i => hp i) sub).1
  rw [← part (fun i => tan (x.2 i)),← part x.2,
    show (∑ i ∈ s, x.2 i) = π - x.2 j by linarith, tan_pi_sub] at t
  have eq : tan (x.2 j) + ∑ i ∈ s, tan (x.2 i) = ∑ i, tan (x.2 i) :=
    Finset.add_sum_erase _ (fun i => tan (x.2 i)) (Finset.mem_univ j)
  exact ne_of_lt (by linarith)

theorem smooth_realization [Nonempty ι] (hn : 3 ≤ Fintype.card ι) {a : ι → ℝ}
    (h : Admissible a) :
    ∃ g : Coord ι → Coord ι, ContDiffAt ℝ 2 g (π,a) ∧
      ∀ᶠ y in 𝓝 (π,a), 0 < (g y).1 ∧ (∀ i, 0 < (g y).2 i) ∧ chart (g y) = y := by
  obtain ⟨R,θ,hr,hp,hs,he⟩ := arc_existence h
  let x : Coord ι := (R,θ)
  have eq : chart x = (π,a) := Prod.ext hs (funext fun i => (he i).symm)
  obtain ⟨g,eg,cg,right⟩ := inverse_chart x (kernel_all hn hr hp hs)
  rw [eq] at eg cg right
  have cr : ContinuousAt (fun y => (g y).1) (π,a) := cg.continuousAt.fst
  have ct (i : ι) : ContinuousAt (fun y => (g y).2 i) (π,a) :=
    (continuous_apply i).continuousAt.comp cg.continuousAt.snd
  have pos : ∀ᶠ y in 𝓝 (π,a), ∀ i, 0 < (g y).2 i :=
    Filter.eventually_all.mpr fun i => (ct i).eventually (lt_mem_nhds (by
      change 0 < (g (π,a)).2 i; rw [eg]; exact hp i))
  have r : ∀ᶠ y in 𝓝 (π,a), 0 < (g y).1 := cr.eventually (lt_mem_nhds (by
    change 0 < (g (π,a)).1; rw [eg]; exact hr))
  exact ⟨g,cg,r.and (pos.and right)⟩
end
end Polygon

