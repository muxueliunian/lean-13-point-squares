import Kurz13

/-!
Direct formulation of the maximum in Kurz, arXiv:2112.12716v2,
Section 5, pp. 32–33, Conjecture 53. The attainable counts below are
defined without referring to the directed-side enumeration.
-/

namespace Kurz
open Finset
noncomputable section

/-- Two distinct points cannot be vertices of two different squares. -/
def NoRepeatedPair (F : Family) : Prop :=
  ∀ x y : Point, x ≠ y → ∀ A ∈ F, ∀ B ∈ F,
    x ∈ A → y ∈ A → x ∈ B → y ∈ B → A = B

/-- Counts of *all* metric squares on admissible sets of 13 real points. -/
def MetricCounts : Set ℕ :=
  {n | ∃ (P : Finset Point) (F : Family), P.card = 13 ∧
    (∀ S : Finset Point, S ∈ F ↔ S ⊆ P ∧ MetricSquare S) ∧
    NoRepeatedPair F ∧ F.card = n}

theorem noRepeatedPair_iff {F : Family} : NoRepeatedPair F ↔ Compatible F := by
  constructor
  · intro h A ha B hb hne
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
    obtain ⟨hyA,hyB⟩ := mem_inter.mp hy
    by_contra hxy
    exact hne (h x y hxy A ha B hb hxA hyA hxB hyB)
  · intro h x y hxy A ha B hb hxA hyA hxB hyB
    by_contra hne
    exact hxy (card_le_one.mp (h A ha B hb hne)
      x (mem_inter.mpr ⟨hxA,hxB⟩) y (mem_inter.mpr ⟨hyA,hyB⟩))

theorem metricCounts_iff {n : ℕ} : n ∈ MetricCounts ↔
    ∃ P : Finset Point, P.card = 13 ∧ Compatible (squares P) ∧ (squares P).card = n := by
  constructor
  · rintro ⟨P,F,hP,hF,hpair,hn⟩
    have he : F = squares P := by
      ext S
      exact (hF S).trans mem_squares_real.symm
    subst F
    exact ⟨P,hP,noRepeatedPair_iff.mp hpair,hn⟩
  · rintro ⟨P,hP,hc,hn⟩
    exact ⟨P,squares P,hP,fun _ => mem_squares_real,noRepeatedPair_iff.mpr hc,hn⟩

/-- The witness supplies attainment. Only the upper bound remains in
    the definition of Conjecture53. -/
theorem metric_iff : Conjecture53 ↔ IsGreatest MetricCounts 7 := by
  constructor
  · intro h
    refine ⟨metricCounts_iff.mpr lowerSeven, ?_⟩
    intro n hn
    obtain ⟨P,hP,hc,rfl⟩ := metricCounts_iff.mp hn
    exact h P hP hc
  · intro h P hP hc
    exact h.2 (metricCounts_iff.mpr ⟨P,hP,hc,rfl⟩)

#print axioms noRepeatedPair_iff
#print axioms metricCounts_iff
#print axioms metric_iff

end
end Kurz
