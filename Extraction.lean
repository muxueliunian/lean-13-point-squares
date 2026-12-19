import Kurz13
import ExtractionBase
import Cover
import HighCover
import PathFive

/-! Extracting a five-square configuration from eight marked squares.
The graph R records missing intersections. L records double intersections.
A three-vertex cover of R containing a length-two path of L leaves the
desired five squares and omits the two points attached to the path. -/

namespace Kurz
open Finset
noncomputable section
namespace E8

variable {Q : Finset Point} {F : Family} {A B C X Y : Block} {p : Point}

/-- A double intersection on A cannot also be a higher intersection of A
with the very same neighbour. -/
theorem non_double (hc : Core Q F) (ha : A ∈ F) (hpa : p ∈ A) (hne : d F p ≠ 2)
    (hb : B ∈ good F A) : p ∉ B := by
  obtain ⟨hbF,hneAB,q,hqa,hqb,hdq⟩ := mem_filter.mp hb
  intro hpb
  have he : p = q := card_le_one.mp (comp hc A ha B hbF hneAB)
    p (mem_inter.mpr ⟨hpa,hpb⟩) q (mem_inter.mpr ⟨hqa,hqb⟩)
  exact hne (he.symm ▸ hdq)

theorem higher (hne : A ≠ B) (hr : ¬ R A B) (hl : ¬ L F A B) :
    ∃ p ∈ A, p ∈ B ∧ d F p ≠ 2 := by
  have hp : 0 < (A ∩ B).card := Nat.pos_of_ne_zero (fun h => hr ⟨hne,h⟩)
  obtain ⟨p,h⟩ := card_pos.mp hp
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  exact ⟨p,ha,hb,fun hd => hl ⟨hne,p,ha,hb,hd⟩⟩

/-- If three or more points of A have degree two, any missing edge
outside A that misses its double neighbours must have an endpoint
disjoint from A. -/
theorem one_free (hc : Core Q F) (ha : A ∈ F) (hg : 3 ≤ (good F A).card)
    (hxy : R X Y) (hxa : X ≠ A) (hya : Y ≠ A)
    (hx : ¬ L F A X) (hy : ¬ L F A Y) : R A X ∨ R A Y := by
  by_cases hr : R A X
  · exact Or.inl hr
  by_cases hs : R A Y
  · exact Or.inr hs
  obtain ⟨p,hpa,hpx,hdp⟩ := higher hxa.symm hr hx
  obtain ⟨q,hqa,hqy,hdq⟩ := higher hya.symm hs hy
  let S := A.filter (fun p => d F p = 2)
  have hsum : (A \ S).card + S.card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset _ A)
  have hge : 3 ≤ S.card := (good_count hc ha) ▸ hg
  have h4 := (sq hc A ha).1
  have hs : (A \ S).card ≤ 1 := by omega
  have he : p = q := card_le_one.mp hs
    _ (mem_sdiff.mpr ⟨hpa,fun h => hdp (mem_filter.mp h).2⟩)
    _ (mem_sdiff.mpr ⟨hqa,fun h => hdq (mem_filter.mp h).2⟩)
  exact (rsep hxy hpx (he.symm ▸ hqy)).elim

theorem common_count {S : Family} (h8 : F.card = 8) (ha : A ∈ F) (hb : B ∈ F) (hne : A ≠ B)
    (hc : Covers F A B) (hs : S ⊆ F)
    (hmiss : ∀ X ∈ S, X ∉ good F A ∧ X ∉ good F B)
    (hbig : 8 < (good F A).card + (good F B).card + S.card) : PathCover F := by
  have hsub : good F A ∪ good F B ⊆ F \ S := by
    intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun h => (hmiss X h).1 hx⟩
    · exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun h => (hmiss X h).2 hx⟩
  have hle := card_le_card hsub
  have hsum := card_union_add_card_inter (good F A) (good F B)
  have he := card_sdiff_add_card_eq_card hs
  exact common_neighbor ha hb hne hc (by omega)

/-- All three missing pairs form a triangle. -/
theorem triangle (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F)
    (hb : B ∈ F) (hx : X ∈ F) (hab : R A B) (hax : R A X) (hbx : R B X)
    (hcover : Covers F A B) : PathCover F := by
  have hma : 1 < (bad F A).card := one_lt_card.mpr
    ⟨B,mem_filter.mpr ⟨hb,hab⟩,X,mem_filter.mpr ⟨hx,hax⟩,hbx.1⟩
  have hmb : 1 < (bad F B).card := one_lt_card.mpr
    ⟨A,mem_filter.mpr ⟨ha,rs hab⟩,X,mem_filter.mpr ⟨hx,hbx⟩,hax.1⟩
  have hga := good_lower hc h8 ha
  have hgb := good_lower hc h8 hb
  have hs : ({A,B,X} : Family).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab.1,hax.1]),card_pair hbx.1]
  apply common_count (S:={A,B,X}) h8 ha hb hab.1 hcover
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hx))) _ (by omega)
  intro Y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨fun h => (mem_filter.mp h).2.1 rfl,fun h => excl (rs hab) (mem_filter.mp h).2⟩
  · exact ⟨fun h => excl hab (mem_filter.mp h).2,fun h => (mem_filter.mp h).2.1 rfl⟩
  · exact ⟨fun h => excl hax (mem_filter.mp h).2,fun h => excl hbx (mem_filter.mp h).2⟩

/-- A is incident with two missing edges. X is a common missing neighbour
of A and B, and A meets B at a point of multiplicity at least three. -/
theorem chain (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F) (hb : B ∈ F)
    (hx : X ∈ F) (hab : A ≠ B) (hax : R A X) (hbx : R B X)
    (hga : 3 ≤ (good F A).card) (hpa : p ∈ A) (hpb : p ∈ B) (hd : d F p ≠ 2)
    (hcover : Covers F A B) : PathCover F := by
  have hmb := card_pos.mpr (show (bad F B).Nonempty from ⟨X,mem_filter.mpr ⟨hx,hbx⟩⟩)
  have hgb := good_lower hc h8 hb
  have hge := lo hc p ((sq hc A ha).2 hpa)
  let S := F.filter (fun D => p ∈ D)
  have hs : S.card = d F p := rfl
  have hn : X ∉ S := fun h => rsep hax hpa (mem_filter.mp h).2
  apply common_count (S:=insert X S) h8 ha hb hab hcover
    (insert_subset hx (filter_subset _ F)) _ (by rw [card_insert_of_notMem hn]; omega)
  intro Y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨fun h => excl hax (mem_filter.mp h).2,fun h => excl hbx (mem_filter.mp h).2⟩
  · have hpy := (mem_filter.mp hy).2
    exact ⟨fun h => non_double hc ha hpa hd h hpy, fun h => non_double hc hb hpb hd h hpy⟩

theorem handle_rest (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F)
    (hga : 3 ≤ (good F A).card) (hm : missing (F.erase A) ≤ 2)
    (hx : X ∈ F.erase A) (hy : Y ∈ F.erase A) (hxy : R X Y)
    (hax : R A X) : PathCover F := by
  have hcov := end_cover hm hy hx (rs hxy)
  obtain ⟨_,hxF⟩ := mem_erase.mp hx
  obtain ⟨hya,hyF⟩ := mem_erase.mp hy
  by_cases hr : R A Y
  · exact triangle hc h8 ha hyF hxF hr hax (rs hxy) hcov
  by_cases hl : L F A Y
  · exact add_neighbor ha (mem_filter.mpr ⟨hyF,hl⟩) (by omega) hcov
  obtain ⟨p,hpa,hpy,hd⟩ := higher hya.symm hr hl
  exact chain hc h8 ha hyF hxF hya.symm hax (rs hxy) hga hpa hpy hd hcov

/-- A vertex of missing degree at least two leaves at most one missing
edge upon deletion. Select the other two vertices according to that edge. -/
theorem nonmatching (hc : Core Q F) (h8 : F.card = 8)
    (ha : A ∈ F) (hma : 2 ≤ (bad F A).card) : PathCover F := by
  have hga : 3 ≤ (good F A).card := le_trans (Nat.succ_le_succ hma) (good_lower hc h8 ha)
  have hm : missing (F.erase A) ≤ 2 := by
    have hu := bound hc h8
    rw [remove_missing ha] at hu
    omega
  by_cases h : ∃ X ∈ F.erase A, ∃ Y ∈ F.erase A, R X Y
  · obtain ⟨X,hx,Y,hy,hxy⟩ := h
    by_cases hax : L F A X
    · exact add_neighbor ha (mem_filter.mpr ⟨(mem_erase.mp hx).2,hax⟩)
        (by omega) (end_cover hm hx hy hxy)
    by_cases hay : L F A Y
    · exact add_neighbor ha (mem_filter.mpr ⟨(mem_erase.mp hy).2,hay⟩)
        (by omega) (end_cover hm hy hx (rs hxy))
    rcases one_free hc ha hga hxy (mem_erase.mp hx).1 (mem_erase.mp hy).1 hax hay with hr|hr
    · exact handle_rest hc h8 ha hga hm hx hy hxy hr
    · exact handle_rest hc h8 ha hga hm hy hx (rs hxy) hr
  · obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (good F A).card by omega)
    apply add_neighbor ha hb (by omega)
    intro X hx Y hy hxy
    exact h ⟨X,(mem_erase.mp hx).2,Y,(mem_erase.mp hy).2,hxy⟩

theorem no_high_degree (hc : Core Q F) (h8 : F.card = 8)
    (hn : ∀ p ∈ Q, d F p ≠ 4) (A) (ha : A ∈ F) :
    (good F A).card = (bad F A).card + 1 := by
  have he : A.filter (fun p => d F p = 4) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpa, hd⟩ := mem_filter.mp hp
    exact hn p ((sq hc A ha).2 hpa) hd
  rw [local_degree hc h8 ha,he,card_empty,Nat.add_zero]

/-- Split first on a vertex of missing degree two or more, then on a
fourfold point. The remaining missing edges form a matching of size three. -/
theorem path_cover (hc : Core Q F) (h8 : F.card = 8) : PathCover F := by
  by_cases h : ∃ A ∈ F, 2 ≤ (bad F A).card
  · obtain ⟨A,ha,hm⟩ := h
    exact nonmatching hc h8 ha hm
  by_cases h4 : ∃ p ∈ Q, d F p = 4
  · obtain ⟨p,hp,hd⟩ := h4
    exact high_cover hc h8 hp hd
  have hn : ∀ p ∈ Q, d F p ≠ 4 := fun p hp hd => h4 ⟨p,hp,hd⟩
  have hr : ∀ A ∈ F, (bad F A).card ≤ 1 := by
    intro A ha
    have ht : ¬ 2 ≤ (bad F A).card := fun he => h ⟨A,ha,he⟩
    omega
  exact cover_matching F R (L F) h8 (fun _ _ => rs) (fun _ he => he.1 rfl)
    (fun _ _ => ls) (fun _ he => he.1 rfl) (fun _ _ => excl) hr
    (exact_total hc h8 hn) (no_high_degree hc h8 hn)

end E8

/-- An eight-square core on thirteen points contains five pairwise
intersecting squares whose union has at most eleven points. -/
theorem extraction8 : Extraction8 := by
  intro Q F hc h8
  exact E8.path_five hc h8 (E8.path_cover hc h8)

#print axioms extraction8

end
end Kurz
