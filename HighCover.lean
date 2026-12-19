import HighBase

/-! A fourfold point forces a useful path of length two. The two neighbours
of a square through the point account for two double contacts. Any missed
pair would have to share the only remaining vertex. -/
namespace Kurz.E8
open Finset

variable {Q : Finset Point} {F : Family} {p : Point} {A B : Block}

private theorem high_meets (hc : Core Q F) (h8 : F.card = 8)
    (hp : p ∈ Q) (hd : d F p = 4) (ha : A ∈ F) (hpa : p ∈ A) (hb : B ∈ F) :
    ¬R A B := by
  intro h
  have hn : 0 < (bad F A).card := card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,h⟩⟩
  rw [high_universal hc h8 hp hd ha hpa] at hn
  omega

theorem high_cover (hc : Core Q F) (h8 : F.card = 8)
    (hp : p ∈ Q) (hd : d F p = 4) : PathCover F := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (F.filter (fun X => p ∈ X)).card by
    change 0 < d F p
    omega)
  obtain ⟨ha,hpa⟩ := mem_filter.mp hA
  have hbig : 1 < (good F A).card := by
    rw [local_degree hc h8 ha]
    have hn : 0 < (A.filter (fun x => d F x = 4)).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hpa,hd⟩⟩
    omega
  obtain ⟨B,hb',C,hc',hne⟩ := one_lt_card.mp hbig
  obtain ⟨hb,hab⟩ := mem_filter.mp hb'
  obtain ⟨hcF,hac⟩ := mem_filter.mp hc'
  apply mkPath ha hb hcF hne hab hac
  obtain ⟨nab,q,hqa,hqb,hq⟩ := hab
  obtain ⟨nac,r,hra,hrc,hr⟩ := hac
  obtain ⟨U,_,_,_,hu⟩ := two_rest ha hqa hq
  obtain ⟨V,_,_,_,hv⟩ := two_rest ha hra hr
  have eb := hu B hb hqb nab.symm
  have ec := hv C hcF hrc nac.symm
  have hqr : q ≠ r := by
    intro h
    exact hne (eb.trans (hu C hcF (h.symm ▸ hrc) nac.symm).symm)
  have hqp : q ≠ p := by rintro rfl; omega
  have hrp : r ≠ p := by rintro rfl; omega
  let S := ((A.erase p).erase q).erase r
  have hq' : q ∈ A.erase p := mem_erase.mpr ⟨hqp,hqa⟩
  have hr' : r ∈ (A.erase p).erase q :=
    mem_erase.mpr ⟨hqr.symm,mem_erase.mpr ⟨hrp,hra⟩⟩
  have hs : S.card ≤ 1 := by
    dsimp [S]
    rw [card_erase_of_mem hr',card_erase_of_mem hq',card_erase_of_mem hpa,(sq hc A ha).1]
  have single (X : Block) (hx : X ∈ F) (xa : X ≠ A) (xb : X ≠ B) (xc : X ≠ C)
      (hxp : p ∉ X) : ∃ x ∈ S, x ∈ X := by
    have hn : (A ∩ X).card ≠ 0 :=
      fun h => high_meets hc h8 hp hd ha hpa hx ⟨xa.symm,h⟩
    obtain ⟨x,hx'⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hxa,hxx⟩ := mem_inter.mp hx'
    have hxq : x ≠ q := by
      intro e
      exact xb ((hu X hx (e ▸ hxx) xa).trans eb.symm)
    have hxr : x ≠ r := by
      intro e
      exact xc ((hv X hx (e ▸ hxx) xa).trans ec.symm)
    have hxp' : x ≠ p := by intro e; exact hxp (e ▸ hxx)
    exact ⟨x,mem_erase.mpr ⟨hxr,mem_erase.mpr ⟨hxq,mem_erase.mpr ⟨hxp',hxa⟩⟩⟩,hxx⟩
  intro X hx xa xb xc Y hy ya yb yc hxy
  obtain ⟨x,hxS,hxx⟩ := single X hx xa xb xc
    (fun hm => high_meets hc h8 hp hd hx hm hy hxy)
  obtain ⟨y,hyS,hyy⟩ := single Y hy ya yb yc
    (fun hm => high_meets hc h8 hp hd hy hm hx (rs hxy))
  exact rsep hxy hxx ((card_le_one.mp hs x hxS y hyS).symm ▸ hyy)

#print axioms high_cover
end Kurz.E8
