import Kurz13

namespace Kurz
open Finset
noncomputable section

/-- Ten vertices, one per unordered pair of squares. -/
def ShapeTen (S : Finset Point) : Prop :=
  ∃ a b c d e f g h j k : Point,
    [a,b,c,d,e,f,g,h,j,k].Nodup ∧ S = {a,b,c,d,e,f,g,h,j,k} ∧
    IsSquare {a,b,c,d} ∧ IsSquare {a,e,f,g} ∧ IsSquare {b,e,h,j} ∧
    IsSquare {c,f,h,k} ∧ IsSquare {d,g,j,k}

/-- Eleven vertices, with a unique triple intersection o. -/
def ShapeEleven (S : Finset Point) : Prop :=
  ∃ o p a b c d e f g h j : Point,
    [o,p,a,b,c,d,e,f,g,h,j].Nodup ∧ S = {o,p,a,b,c,d,e,f,g,h,j} ∧
    IsSquare {p,a,b,c} ∧ IsSquare {p,d,e,f} ∧ IsSquare {o,a,d,g} ∧
    IsSquare {o,b,e,h} ∧ IsSquare {o,c,f,j}

namespace ShapeProof

private def degree (H : Family) (x : Point) := (H.filter fun A => x ∈ A).card
private def loss (n : ℕ) := n * (n - 1) + 2 - (n + n)

private theorem loss_spec (n : ℕ) (hn : 0 < n) (hn' : n ≤ 5) :
    loss n + (n + n) = n * (n - 1) + 2 ∧
    (n ≤ 2 → loss n = 0) ∧ (3 ≤ n → 2 ≤ loss n) ∧ (4 ≤ n → 6 ≤ loss n) := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

/-- Each degree-three point uses two units of the available excess.
    A degree-four point alone would require six units. -/
private theorem degree_cases (H : Family) (hf : Five H)
    (hs : H ⊆ squares (H.biUnion id)) :
    ((H.biUnion id).card = 10 ∧ ∀ x ∈ H.biUnion id, degree H x ≤ 2) ∨
    ((H.biUnion id).card = 11 ∧ ∃ o, degree H o = 3 ∧
      ∀ x ∈ H.biUnion id, x ≠ o → degree H x ≤ 2) := by
  let S := H.biUnion id
  have hsize : S.card ≤ 11 := hf.2.1
  have hH : H.card = 5 := hf.1
  have hF : ∀ A ∈ H, A.card = 4 ∧ A ⊆ S := fun A ha => square_family S A (hs ha)
  have hdeg : ∑ x ∈ S, degree H x = 20 := by
    unfold degree
    rw [degree_sum hF, hH]
  have hinter : ∑ x ∈ S, degree H x * (degree H x - 1) = 20 := by
    unfold degree
    rw [ordered_intersection_sum hF]
    have heq : ∀ A ∈ H, ∑ B ∈ H.erase A, (A ∩ B).card = 4 := by
      intro A hA
      rw [sum_const_nat (m := 1) (fun B hb =>
        hf.2.2 A hA B (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm),
        card_erase_of_mem hA, hH]
    rw [sum_const_nat heq, hH]
  have hpos (x : Point) (hx : x ∈ S) : 0 < degree H x := by
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    exact card_pos.mpr ⟨A, mem_filter.mpr ⟨hA,hxA⟩⟩
  have hle (x : Point) : degree H x ≤ 5 := (card_filter_le _ _).trans_eq hH
  let L := fun x => loss (degree H x)
  have hsum : (∑ x ∈ S, L x) + 20 = S.card * 2 := by
    have aux : ∑ x ∈ S, (L x + (degree H x + degree H x)) =
        ∑ x ∈ S, (degree H x * (degree H x - 1) + 2) :=
      sum_congr rfl fun x hx => (loss_spec _ (hpos x hx) (hle x)).1
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hdeg, hinter,
      sum_const_nat (m := 2) (fun _ _ => rfl)] at aux
    omega
  by_cases h : ∀ x ∈ S, degree H x ≤ 2
  · have hz : ∑ x ∈ S, L x = 0 :=
      sum_eq_zero fun x hx => (loss_spec _ (hpos x hx) (hle x)).2.1 (h x hx)
    exact Or.inl ⟨show S.card = 10 by omega, h⟩
  push_neg at h
  obtain ⟨o,ho,h3⟩ := h
  have hspec := loss_spec _ (hpos o ho) (hle o)
  have h2 : 2 ≤ L o := hspec.2.2.1 h3
  have hsplit := sum_erase_add S L ho
  have hdo : degree H o = 3 := by
    by_contra hne
    have h6 : 6 ≤ L o := hspec.2.2.2 (by omega)
    omega
  refine Or.inr ⟨show S.card = 11 by omega, o,hdo,?_⟩
  intro x hx hne
  have hsplit' := sum_erase_add (S.erase o) L (mem_erase.mpr ⟨hne,hx⟩)
  by_contra hgt
  have h2' : 2 ≤ L x := (loss_spec _ (hpos x hx) (hle x)).2.2.1 (by omega)
  omega

/-- A contact of two named squares which is on no third square. -/
private structure Contact (H : Family) (A B : Finset Point) (x : Point) : Prop where
  ha : A ∈ H
  hb : B ∈ H
  ab : A ≠ B
  xa : x ∈ A
  xb : x ∈ B
  small : degree H x ≤ 2

variable {H : Family} {A B C D E : Finset Point} {x y z w o : Point}

private theorem Contact.flip (h : Contact H A B x) : Contact H B A x :=
  ⟨h.hb,h.ha,h.ab.symm,h.xb,h.xa,h.small⟩

private theorem Contact.ne (h : Contact H A B x) (k : Contact H A C y) (bc : B ≠ C) :
    x ≠ y := by
  rintro rfl
  have hsub : {A,B,C} ⊆ H.filter (fun F => x ∈ F) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨h.ha,h.xa⟩, ⟨h.hb,h.xb⟩, k.hb,k.xb⟩
  have hcard : ({A,B,C} : Family).card = 3 :=
    card_eq_three.mpr ⟨A,B,C,h.ab,k.ab,bc,rfl⟩
  have hle := (card_le_card hsub).trans h.small
  omega

private theorem getContact (hf : Five H) (ha : A ∈ H) (hb : B ∈ H) (ab : A ≠ B)
    (hsmall : ∀ x ∈ A, degree H x ≤ 2) : ∃ x, Contact H A B x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (hf.2.2 A ha B hb ab)
  obtain ⟨xa,xb⟩ := mem_inter.mp (show x ∈ A ∩ B by rw [hx]; exact mem_singleton_self _)
  exact ⟨x,ha,hb,ab,xa,xb,hsmall x xa⟩

private theorem labelFour (hc : A.card = 4)
    (hx : Contact H A B x) (hy : Contact H A C y)
    (hz : Contact H A D z) (hw : Contact H A E w)
    (bc : B ≠ C) (bd : B ≠ D) (be : B ≠ E) (cd : C ≠ D) (ce : C ≠ E) (de : D ≠ E) :
    A = {x,y,z,w} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hx.xa,hy.xa,hz.xa,hw.xa⟩
  · rw [hc]
    exact le_of_eq (card_eq_four.mpr ⟨x,y,z,w,hx.ne hy bc,hx.ne hz bd,hx.ne hw be,
      hy.ne hz cd,hy.ne hw ce,hz.ne hw de,rfl⟩).symm

private theorem labelThree (hc : C.card = 4) (ho : o ∈ C)
    (ha : o ∉ A) (hb : o ∉ B) (ab : A ≠ B)
    (hx : Contact H A C x) (hy : Contact H B C y) : ∃ z, C = {o,x,y,z} := by
  have hcard : ({o,x,y} : Finset Point).card = 3 :=
    card_eq_three.mpr ⟨o,x,y,fun h => ha (h.symm ▸ hx.xa),
      fun h => hb (h.symm ▸ hy.xa),hx.flip.ne hy.flip ab,rfl⟩
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (show
    ({o,x,y} : Finset Point).card < C.card by omega)
  have ht : insert z ({o,x,y} : Finset Point) = C := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hz,ho,hx.xb,hy.xb⟩
    · rw [card_insert_of_notMem hz', hcard, hc]
  exact ⟨z, by rw [← ht]; ext; simp only [mem_insert,mem_singleton]; tauto⟩

private theorem nodup_of_size {l : List Point} (h : l.toFinset.card = l.length) : l.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦l⟧)).mp h

private theorem isSquare_of_label (hs : H ⊆ squares (H.biUnion id)) (ha : A ∈ H)
    (he : A = B) : IsSquare B := he ▸ (mem_squares.mp (hs ha)).2

private theorem ten (hf : Five H) (hs : H ⊆ squares (H.biUnion id))
    (hcard : (H.biUnion id).card = 10) (hsmall : ∀ x ∈ H.biUnion id, degree H x ≤ 2) :
    ShapeTen (H.biUnion id) := by
  obtain ⟨A,T,hAT,hTH,hT⟩ := card_eq_succ.mp hf.1
  obtain ⟨B,C,D,E,bc,bd,be,cd,ce,de,hTE⟩ := card_eq_four.mp hT
  rw [hTE] at hAT hTH
  simp only [mem_insert, mem_singleton, not_or] at hAT
  obtain ⟨ab,ac,ad,ae⟩ := hAT
  have hH := hTH.symm
  have ha : A ∈ H := by rw [hH]; simp
  have hb : B ∈ H := by rw [hH]; simp
  have hc : C ∈ H := by rw [hH]; simp
  have hd : D ∈ H := by rw [hH]; simp
  have he : E ∈ H := by rw [hH]; simp
  have sm (F : Finset Point) (hF : F ∈ H) (x : Point) (hx : x ∈ F) : degree H x ≤ 2 :=
    hsmall x (mem_biUnion.mpr ⟨F,hF,hx⟩)
  obtain ⟨a,ua⟩ := getContact hf ha hb ab (sm A ha)
  obtain ⟨b,ub⟩ := getContact hf ha hc ac (sm A ha)
  obtain ⟨c,uc⟩ := getContact hf ha hd ad (sm A ha)
  obtain ⟨d,ud⟩ := getContact hf ha he ae (sm A ha)
  obtain ⟨e,ue⟩ := getContact hf hb hc bc (sm B hb)
  obtain ⟨f,uf⟩ := getContact hf hb hd bd (sm B hb)
  obtain ⟨g,ug⟩ := getContact hf hb he be (sm B hb)
  obtain ⟨h,uh⟩ := getContact hf hc hd cd (sm C hc)
  obtain ⟨j,uj⟩ := getContact hf hc he ce (sm C hc)
  obtain ⟨k,uk⟩ := getContact hf hd he de (sm D hd)
  have size (F : Finset Point) (hF : F ∈ H) : F.card = 4 :=
    square_card (mem_squares.mp (hs hF)).2
  have lA := labelFour (size A ha) ua ub uc ud bc bd be cd ce de
  have lB := labelFour (size B hb) ua.flip ue uf ug ac ad ae cd ce de
  have lC := labelFour (size C hc) ub.flip ue.flip uh uj ab ad ae bd be de
  have lD := labelFour (size D hd) uc.flip uf.flip uh.flip uk ab ac ae bc be ce
  have lE := labelFour (size E he) ud.flip ug.flip uj.flip uk.flip ab ac ad bc bd cd
  have heq : H.biUnion id = {a,b,c,d,e,f,g,h,j,k} := by
    rw [hH,lA,lB,lC,lD,lE]
    simp only [biUnion_insert,singleton_biUnion,id_eq,insert_union,singleton_union,
      insert_comm,insert_idem]
    simp
  refine ⟨a,b,c,d,e,f,g,h,j,k, nodup_of_size ?_, heq, isSquare_of_label hs ha lA,
    isSquare_of_label hs hb lB,isSquare_of_label hs hc lC,isSquare_of_label hs hd lD,
    isSquare_of_label hs he lE⟩
  rw [heq] at hcard
  simpa only [List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil] using hcard

private theorem eleven (hf : Five H) (hs : H ⊆ squares (H.biUnion id))
    (hcard : (H.biUnion id).card = 11) (ho : degree H o = 3)
    (hsmall : ∀ x ∈ H.biUnion id, x ≠ o → degree H x ≤ 2) :
    ShapeEleven (H.biUnion id) := by
  let T := H.filter (fun F => o ∈ F)
  have ht : T ⊆ H := filter_subset _ _
  have ht3 : T.card = 3 := ho
  have ht2 : (H \ T).card = 2 := by rw [card_sdiff_of_subset ht, hf.1, ht3]
  obtain ⟨C,D,E,cd,ce,de,hT⟩ := card_eq_three.mp ht3
  obtain ⟨A,B,ab,hU⟩ := card_eq_two.mp ht2
  have hH : H = {A,B,C,D,E} := by
    have hu := (sdiff_union_of_subset ht).symm
    rw [hU,hT,insert_union,singleton_union] at hu
    exact hu
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp (show A ∈ H \ T by rw [hU]; simp)
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp (show B ∈ H \ T by rw [hU]; simp)
  have oa : o ∉ A := fun h => ha' (mem_filter.mpr ⟨ha,h⟩)
  have ob : o ∉ B := fun h => hb' (mem_filter.mpr ⟨hb,h⟩)
  rw [hT] at ha' hb'
  simp only [mem_insert, mem_singleton, not_or] at ha' hb'
  obtain ⟨ac,ad,ae⟩ := ha'
  obtain ⟨bc,bd,be⟩ := hb'
  obtain ⟨hc,oc⟩ := mem_filter.mp (show C ∈ T by rw [hT]; simp)
  obtain ⟨hd,od⟩ := mem_filter.mp (show D ∈ T by rw [hT]; simp)
  obtain ⟨he,oe⟩ := mem_filter.mp (show E ∈ T by rw [hT]; simp)
  have sm (F : Finset Point) (hF : F ∈ H) (hn : o ∉ F) (x : Point) (hx : x ∈ F) :
      degree H x ≤ 2 :=
    hsmall x (mem_biUnion.mpr ⟨F,hF,hx⟩) (fun h => hn (h ▸ hx))
  obtain ⟨p,up⟩ := getContact hf ha hb ab (sm A ha oa)
  obtain ⟨a,ua⟩ := getContact hf ha hc ac (sm A ha oa)
  obtain ⟨b,ub⟩ := getContact hf ha hd ad (sm A ha oa)
  obtain ⟨c,uc⟩ := getContact hf ha he ae (sm A ha oa)
  obtain ⟨d,ud⟩ := getContact hf hb hc bc (sm B hb ob)
  obtain ⟨e,ue⟩ := getContact hf hb hd bd (sm B hb ob)
  obtain ⟨f,uf⟩ := getContact hf hb he be (sm B hb ob)
  have size (F : Finset Point) (hF : F ∈ H) : F.card = 4 :=
    square_card (mem_squares.mp (hs hF)).2
  have lA := labelFour (size A ha) up ua ub uc bc bd be cd ce de
  have lB := labelFour (size B hb) up.flip ud ue uf ac ad ae cd ce de
  obtain ⟨g,lC⟩ := labelThree (size C hc) oc oa ob ab ua ud
  obtain ⟨h,lD⟩ := labelThree (size D hd) od oa ob ab ub ue
  obtain ⟨j,lE⟩ := labelThree (size E he) oe oa ob ab uc uf
  have heq : H.biUnion id = {o,p,a,b,c,d,e,f,g,h,j} := by
    rw [hH,lA,lB,lC,lD,lE]
    simp only [biUnion_insert,singleton_biUnion,id_eq,insert_union,singleton_union,
      insert_comm,insert_idem]
  refine ⟨o,p,a,b,c,d,e,f,g,h,j, nodup_of_size ?_, heq, isSquare_of_label hs ha lA,
    isSquare_of_label hs hb lB,isSquare_of_label hs hc lC,isSquare_of_label hs hd lD,
    isSquare_of_label hs he lE⟩
  rw [heq] at hcard
  simpa only [List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil] using hcard

end ShapeProof

/-- Classify the five chosen squares by their vertex incidences. This part needs
    no restrictions on the other squares supported by the same points. -/
theorem shapes_of_five (H : Family) (hf : Five H) (hs : H ⊆ squares (H.biUnion id)) :
    ShapeTen (H.biUnion id) ∨ ShapeEleven (H.biUnion id) := by
  rcases ShapeProof.degree_cases H hf hs with ⟨hn,hsml⟩ | ⟨hn,o,ho,hsml⟩
  · exact Or.inl (ShapeProof.ten hf hs hn hsml)
  · exact Or.inr (ShapeProof.eleven hf hs hn ho hsml)

#print axioms shapes_of_five
end
end Kurz
