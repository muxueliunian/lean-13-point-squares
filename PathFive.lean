import ExtractionBase

namespace Kurz
open Finset
noncomputable section
namespace E8

/-- A degree-two point disappears whenever both its incident blocks are removed. -/
private theorem drop_vertex {F T : Family} {A B : Block} {p : Point}
    (ht : T ⊆ F) (ha : A ∈ T) (hb : B ∈ T) (hn : A ≠ B)
    (hp : p ∈ A) (hp' : p ∈ B) (hd : d F p = 2) :
    p ∉ (F \ T).biUnion id := by
  obtain ⟨X,_,_,_,hu⟩ := two_rest (ht ha) hp hd
  have hbx := hu B (ht hb) hp' hn.symm
  intro h
  obtain ⟨Y,hy,hpy⟩ := mem_biUnion.mp h
  obtain ⟨hyF,hyT⟩ := mem_sdiff.mp hy
  have hya : Y ≠ A := by rintro rfl; contradiction
  have hyb : Y = B := (hu Y hyF hpy hya).trans hbx.symm
  exact hyT (hyb.symm ▸ hb)

/-- The two degree-two contacts on the selected path are distinct.
    Removing its three blocks leaves five mutually meeting squares on at most 11 points. -/
theorem path_five {Q : Finset Point} {F : Family} (hc : Core Q F)
    (h8 : F.card = 8) (h : PathCover F) : ∃ H ⊆ F, Five H := by
  obtain ⟨T,ht,h3,hcov,A,ha,B,hb,C,hcT,hbc,⟨hab,p,hpa,hpb,hd⟩,
    ⟨hac,q,hqa,hqc,hd'⟩⟩ := h
  have hpq : p ≠ q := by
    intro h
    subst q
    obtain ⟨D,_,_,_,hu⟩ := two_rest (ht ha) hpa hd
    exact hbc ((hu B (ht hb) hpb hab.symm).trans (hu C (ht hcT) hqc hac.symm).symm)
  refine ⟨F \ T,sdiff_subset,by rw [card_sdiff_of_subset ht,h8,h3],?_,?_⟩
  · have hp := drop_vertex ht ha hb hab hpa hpb hd
    have hq := drop_vertex ht ha hcT hac hqa hqc hd'
    have hs : (F \ T).biUnion id ⊆ Q \ {p,q} := by
      intro x hx
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · obtain ⟨X,hX,hxX⟩ := mem_biUnion.mp hx
        exact (sq hc X (mem_sdiff.mp hX).1).2 hxX
      · simp only [mem_insert,mem_singleton]
        rintro (rfl | rfl) <;> contradiction
    have haQ := (sq hc A (ht ha)).2
    have htQ : ({p,q} : Finset Point) ⊆ Q :=
      insert_subset (haQ hpa) (singleton_subset_iff.mpr (haQ hqa))
    exact (card_le_card hs).trans (by rw [card_sdiff_of_subset htQ,size hc h8,card_pair hpq])
  · intro X hx Y hy hn
    have hl := comp hc X (mem_sdiff.mp hx).1 Y (mem_sdiff.mp hy).1 hn
    have hm : (X ∩ Y).card ≠ 0 := fun hxy => hcov X hx Y hy ⟨hn,hxy⟩
    omega

#print axioms path_five
end E8
end
end Kurz
