import Normalize

/-!
Bridge between the exact Gaussian-integer certificates and the real plane.
The exceptional eleven-point configuration is listed at twice its scale.
-/

namespace Kurz
open Finset

def badSeed : Finset (Pt ℤ) :=
  {(-5,-5),(-5,5),(0,-10),(0,0),(0,10),(20,0),(30,0),(15,-15),(15,15),(5,-5),(5,5)}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem badSeed_incompatible : ¬ Compatible (squares badSeed) := by decide +kernel

noncomputable section

theorem compatible_map_turns {f : Point ↪ Point} {P : Finset Point}
    (hf : PreservesTurns f) (hc : Compatible (squares P)) :
    Compatible (squares (P.map f)) := by
  rw [preserves_squares hf]
  intro D hd E he hn
  obtain ⟨A,ha,rfl⟩ := mem_map.mp hd
  obtain ⟨B,hb,rfl⟩ := mem_map.mp he
  change (A.map f ∩ B.map f).card ≤ 1
  rw [← map_inter, card_map]
  exact hc A ha B hb (fun h => hn (congrArg (onSets f) h))

theorem square_map_turns {f : Point ↪ Point} {A : Finset Point}
    (hf : PreservesTurns f) (ha : IsSquare A) : IsSquare (A.map f) := by
  obtain ⟨x,y,hne,rfl⟩ := ha
  exact ⟨f x, f y, f.injective.ne hne,
    by simp [corners, map_insert, (hf x y).1, (hf x y).2]⟩

theorem seed_subset {B : Finset (Pt ℤ)} {P : Finset Point}
    (h : ∀ p ∈ B, ∃ q ∈ P, GaussianInt.toComplex ⟨p.1,p.2⟩ = cx q) :
    B.map liftPoint ⊆ P := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hr
  obtain ⟨q,hq,he⟩ := h p hp
  have heq : liftPoint p = q := cx_inj ((GaussianInt.toComplex_def₂ ⟨p.1,p.2⟩).symm.trans he)
  exact heq.symm ▸ hq

private def dblPoint : Point ↪ Point :=
  ⟨fun p => (2*p.1, 2*p.2), by
    intro x y h
    have hx : 2*x.1 = 2*y.1 := congrArg Prod.fst h
    have hy : 2*x.2 = 2*y.2 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)⟩

private theorem dblPoint_turns : PreservesTurns dblPoint := by
  intro a b
  constructor <;> apply Prod.ext <;> simp [dblPoint,leftA,leftB] <;> ring

private theorem dblPoint_cx (p : Point) : cx (dblPoint p) = 2 * cx p := by
  rw [two_mul]
  apply Complex.ext <;> simp [cx,dblPoint,two_mul]

/-- A point set containing the exceptional half-integral configuration
    would contain two squares with more than one vertex in common. -/
theorem badSeed_impossible {P : Finset Point} (hc : Compatible (squares P))
    (h : ∀ p ∈ badSeed, ∃ q ∈ P, GaussianInt.toComplex ⟨p.1,p.2⟩ = 2 * cx q) :
    False := by
  have hs : badSeed.map liftPoint ⊆ P.map dblPoint := by
    apply seed_subset
    intro p hp
    obtain ⟨q,hq,he⟩ := h p hp
    exact ⟨dblPoint q, mem_map_of_mem dblPoint hq, he.trans (dblPoint_cx q).symm⟩
  have hsub : squares (badSeed.map liftPoint) ⊆ squares (P.map dblPoint) := by
    intro A ha
    obtain ⟨hA,hq⟩ := mem_squares.mp ha
    exact mem_squares.mpr ⟨hA.trans hs,hq⟩
  have hv := compatible_sub (compatible_map_turns dblPoint_turns hc) hsub
  rw [squares_lift] at hv
  apply badSeed_incompatible
  intro A ha B hb hne
  have ht := hv (liftBlock A) (mem_map_of_mem liftBlock ha) (liftBlock B)
    (mem_map_of_mem liftBlock hb) (liftBlock.injective.ne hne)
  change (A.map liftPoint ∩ B.map liftPoint).card ≤ 1 at ht
  rwa [← map_inter, card_map] at ht

#print axioms compatible_map_turns
#print axioms square_map_turns
#print axioms seed_subset
#print axioms badSeed_incompatible
#print axioms badSeed_impossible

end
end Kurz
