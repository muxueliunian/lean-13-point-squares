import ExtractionBase

namespace Kurz.E8
open Finset
noncomputable section
variable {Q : Finset Point} {F : Family} {p : Point} {A : Block}

/-- The four blocks through p partition the other twelve points into triples. -/
theorem high_partition (hc : Core Q F) (h8 : F.card = 8) (hp : p ∈ Q)
    (hd : d F p = 4) : ∀ q ∈ Q.erase p, d (F.filter fun C => p ∈ C) q = 1 := by
  let G := F.filter fun C => p ∈ C
  have hg : G.card = 4 := hd
  have hu : ∀ q ∈ Q.erase p, d G q ≤ 1 := by
    intro q hq
    apply card_le_one.mpr
    intro B hb C hC
    obtain ⟨hbG, hqb⟩ := mem_filter.mp hb
    obtain ⟨hcG, hqc⟩ := mem_filter.mp hC
    obtain ⟨hbF, hpb⟩ := mem_filter.mp hbG
    obtain ⟨hcF, hpc⟩ := mem_filter.mp hcG
    by_contra hne
    exact (mem_erase.mp hq).1 (card_le_one.mp (comp hc B hbF C hcF hne)
      q (mem_inter.mpr ⟨hqb,hqc⟩) p (mem_inter.mpr ⟨hpb,hpc⟩))
  apply cap_saturated (Q.erase p) (d G) 1 hu
  have htotal : ∑ q ∈ Q, d G q = G.card * 4 :=
    degree_sum (F := G) (fun B hb => sq hc B (mem_filter.mp hb).1)
  have hself : d G p = G.card :=
    congrArg Finset.card (filter_true_of_mem fun _ hb => (mem_filter.mp hb).2)
  rw [← sum_erase_add _ _ hp, hself, hg] at htotal
  rw [card_erase_of_mem hp, size hc h8]
  omega

/-- A block avoiding the centre has four points. Each belongs to just one
of the four blocks through the centre, and no two can belong to the same one. -/
theorem high_universal (hc : Core Q F) (h8 : F.card = 8) (hp : p ∈ Q)
    (hd : d F p = 4) (ha : A ∈ F) (hpa : p ∈ A) : (bad F A).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro B hb
  obtain ⟨hbF, hr⟩ := mem_filter.mp hb
  have hpb : p ∉ B := rsep hr hpa
  let G := F.filter fun C => p ∈ C
  have hg : G.card = 4 := hd
  have hu : ∀ C ∈ G, (B ∩ C).card ≤ 1 := by
    intro C hC
    obtain ⟨hcf,hpc⟩ := mem_filter.mp hC
    exact comp hc B hbF C hcf (fun e => hpb (e.symm ▸ hpc))
  have hsum : (∑ C ∈ G, (B ∩ C).card) = G.card * 1 := by
    rw [← degree_sum_on, hg, ← (sq hc B hbF).1]
    apply sum_const_nat
    intro q hq
    exact high_partition hc h8 hp hd q (mem_erase.mpr
      ⟨fun e => hpb (e ▸ hq), (sq hc B hbF).2 hq⟩)
  have h := cap_saturated G (fun C => (B ∩ C).card) 1 hu hsum A (mem_filter.mpr ⟨ha,hpa⟩)
  exact zero_ne_one ((rs hr).2.symm.trans h)

#print axioms high_universal
end
end Kurz.E8
