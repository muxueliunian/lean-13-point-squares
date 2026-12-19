import Kurz13

namespace Kurz
open Finset
noncomputable section
namespace E8

abbrev Block := Finset Point
variable {Q : Finset Point} {F : Family} {A B C : Block} {p : Point}

def R (A B : Block) := A ≠ B ∧ (A ∩ B).card = 0
def d (F : Family) (p : Point) := (F.filter fun B => p ∈ B).card
def L (F : Family) (A B : Block) := A ≠ B ∧ ∃ p ∈ A, p ∈ B ∧ d F p = 2
instance rdec : DecidableRel R := fun _ _ => Classical.propDecidable _
instance ldec (F : Family) : DecidableRel (L F) := fun _ _ => Classical.propDecidable _
abbrev bad (F : Family) (A : Block) := F.filter (R A)
abbrev good (F : Family) (A : Block) := F.filter (L F A)
theorem rs {X Y : Block} (h : R X Y) : R Y X := ⟨h.1.symm, by rw [inter_comm, h.2]⟩
theorem ls {X Y : Block} (h : L F X Y) : L F Y X := by
  obtain ⟨hne,p,hp,hq,he⟩ := h
  exact ⟨hne.symm,p,hq,hp,he⟩
theorem rsep (h : R A B) (ha : p ∈ A) (hb : p ∈ B) : False :=
  (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_inter.mpr ⟨ha,hb⟩⟩)) h.2
theorem excl (h : R A B) (l : L F A B) : False := by
  obtain ⟨_,p,ha,hb,_⟩ := l
  exact rsep h ha hb
theorem sq (hc : Core Q F) (A) (ha : A ∈ F) : A.card = 4 ∧ A ⊆ Q :=
  square_family Q A (hc.2.1 ha)
theorem comp (hc : Core Q F) : Compatible F := compatible_sub hc.1 hc.2.1
theorem size (hc : Core Q F) (h8 : F.card = 8) : Q.card = 13 := by rw [hc.2.2.1, h8]
theorem lo (hc : Core Q F) (p) (hp : p ∈ Q) : 2 ≤ d F p := hc.2.2.2.2.2 p hp
theorem hi (hc : Core Q F) (h8 : F.card = 8) (p) (hp : p ∈ Q) : d F p ≤ 4 :=
  degree_le_four (size hc h8) (sq hc) (comp hc) p hp

theorem two_rest (ha : A ∈ F) (hp : p ∈ A) (hd : d F p = 2) :
    ∃ B ∈ F, p ∈ B ∧ A ≠ B ∧ ∀ C ∈ F, p ∈ C → C ≠ A → C = B := by
  let S := F.filter (fun B => p ∈ B)
  have h : (S.erase A).card = 1 := by
    rw [card_erase_of_mem (show A ∈ S from mem_filter.mpr ⟨ha,hp⟩)]
    change d F p - 1 = 1
    omega
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (S.erase A).card by omega)
  obtain ⟨hne,hm⟩ := mem_erase.mp hb
  obtain ⟨hbF,hpb⟩ := mem_filter.mp hm
  exact ⟨B,hbF,hpb,hne.symm,fun C hc hpc hca =>
    card_le_one.mp h.le _ (mem_erase.mpr ⟨hca,mem_filter.mpr ⟨hc,hpc⟩⟩) _ hb⟩

theorem good_count (hc : Core Q F) (ha : A ∈ F) :
    (good F A).card = (A.filter (fun p => d F p = 2)).card := by
  have chooseP (B) (hb : B ∈ good F A) : ∃ p ∈ A, p ∈ B ∧ d F p = 2 :=
    (mem_filter.mp hb).2.2
  let f := fun B hb => (chooseP B hb).choose
  have spec (B) (hb : B ∈ good F A) : f B hb ∈ A ∧ f B hb ∈ B ∧ d F (f B hb) = 2 :=
    (chooseP B hb).choose_spec
  apply card_bij f
  · exact fun B hb => mem_filter.mpr ⟨(spec B hb).1,(spec B hb).2.2⟩
  · intro B hb C hC h
    obtain ⟨D,_,_,_,hu⟩ := two_rest ha (spec B hb).1 (spec B hb).2.2
    obtain ⟨hbF,hbL⟩ := mem_filter.mp hb
    obtain ⟨hCF,hCL⟩ := mem_filter.mp hC
    exact (hu B hbF (spec B hb).2.1 hbL.1.symm).trans
      (hu C hCF (h.symm ▸ (spec C hC).2.1) hCL.1.symm).symm
  · intro p hp
    obtain ⟨hpa,hd⟩ := mem_filter.mp hp
    obtain ⟨B,hb,hpb,hne,_⟩ := two_rest ha hpa hd
    have hb' : B ∈ good F A := mem_filter.mpr ⟨hb,hne,p,hpa,hpb,hd⟩
    exact ⟨B,hb',card_le_one.mp (comp hc A ha B hb hne)
      _ (mem_inter.mpr ⟨(spec B hb').1,(spec B hb').2.1⟩) _ (mem_inter.mpr ⟨hpa,hpb⟩)⟩

theorem bad_count (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F) :
    (∑ B ∈ F.erase A, (A ∩ B).card) + (bad F A).card = 7 := by
  have he : bad F A = (F.erase A).filter (R A) := by
    rw [filter_erase, erase_eq_of_notMem (show A ∉ bad F A from
      fun h => (mem_filter.mp h).2.1 rfl)]
  rw [he,card_eq_sum_ones,sum_filter,← sum_add_distrib]
  have h : (F.erase A).card * 1 = 7 := by rw [card_erase_of_mem ha, h8]
  refine Eq.trans (sum_const_nat ?_) h
  intro B hb
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have hu := comp hc A ha B hb hne.symm
  by_cases hr : R A B
  · rw [if_pos hr,hr.2]
  · have hn : (A ∩ B).card ≠ 0 := fun h => hr ⟨hne.symm,h⟩
    rw [if_neg hr]
    omega

theorem row (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F) :
    (∑ p ∈ A, d F p) + (bad F A).card = 11 := by
  unfold d
  rw [degree_sum_on, ← sum_erase_add _ _ ha, inter_self,(sq hc A ha).1]
  rw [Nat.add_right_comm, bad_count hc h8 ha]

theorem local_degree (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F) :
    (good F A).card = (bad F A).card + 1 + (A.filter (fun p => d F p = 4)).card := by
  have he : (∑ p ∈ A, d F p) + (good F A).card =
      (∑ _p ∈ A, (3 : ℕ)) + (A.filter (fun p => d F p = 4)).card := by
    rw [good_count hc ha, card_eq_sum_ones (A.filter (fun p => d F p = 2)),sum_filter,
      card_eq_sum_ones (A.filter (fun p => d F p = 4)),sum_filter,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hl := lo hc p ((sq hc A ha).2 hp)
    have hu := hi hc h8 p ((sq hc A ha).2 hp)
    split <;> split <;> omega
  rw [sum_const_nat (m:=3) (fun _ _ => rfl), (sq hc A ha).1] at he
  have h := row hc h8 ha
  omega

theorem good_lower (hc : Core Q F) (h8 : F.card = 8) (ha : A ∈ F) :
    (bad F A).card + 1 ≤ (good F A).card := by
  rw [local_degree hc h8 ha]
  omega

def missing (F : Family) := ∑ A ∈ F, (bad F A).card
theorem total (hc : Core Q F) (h8 : F.card = 8) :
    (∑ p ∈ Q, d F p * (d F p - 1)) + missing F = 56 := by
  unfold missing d
  rw [ordered_intersection_sum (sq hc), ← sum_add_distrib,
    sum_const_nat (m:=7) (fun _ ha => bad_count hc h8 ha), h8]

theorem bound (hc : Core Q F) (h8 : F.card = 8) : missing F ≤ 6 := by
  have h := total hc h8
  unfold d at h
  rw [ordered_intersection_sum (sq hc)] at h
  have hu := ordered_intersection_lower_of_eight (size hc h8) (sq hc) h8
  omega

theorem exact_total (hc : Core Q F) (h8 : F.card = 8)
    (hn : ∀ p ∈ Q, d F p ≠ 4) : missing F = 6 := by
  have h : (∑ p ∈ Q, d F p * (d F p - 1)) + (∑ _p ∈ Q, (6 : ℕ)) =
      (∑ p ∈ Q, d F p) + (∑ p ∈ Q, d F p) + (∑ p ∈ Q, d F p) + (∑ p ∈ Q, d F p) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hl := lo hc p hp
    have hu := hi hc h8 p hp
    have he := hn p hp
    have hd : d F p = 2 ∨ d F p = 3 := by omega
    rcases hd with h|h <;> rw [h]
  have hs : (∑ p ∈ Q, d F p) = 32 := by unfold d; rw [degree_sum (sq hc),h8]
  rw [sum_const_nat (m:=6) (fun _ _ => rfl), size hc h8, hs] at h
  have ht := total hc h8
  omega

theorem remove_missing (ha : A ∈ F) :
    missing F = missing (F.erase A) + (bad F A).card + (bad F A).card := by
  have h : (F.erase A).filter (R A) = bad F A := by
    rw [filter_erase, erase_eq_of_notMem (show A ∉ bad F A from
      fun h => (mem_filter.mp h).2.1 rfl)]
  unfold missing
  rw [← sum_erase_add _ _ ha]
  congr 1
  rw [← h, card_eq_sum_ones, sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  change (F.filter (R B)).card =
    ((F.erase A).filter (R B)).card + (if R A B then 1 else 0)
  rw [filter_erase]
  by_cases hr : R A B
  · have hin : A ∈ bad F B := mem_filter.mpr ⟨ha, rs hr⟩
    rw [if_pos hr, card_erase_of_mem hin]
    exact (Nat.sub_add_cancel (card_pos.mpr ⟨A,hin⟩)).symm
  · have hn : A ∉ bad F B := fun h => hr (rs (mem_filter.mp h).2)
    rw [if_neg hr, erase_eq_of_notMem hn,Nat.add_zero]

theorem no_edge (h : missing F = 0) (ha : A ∈ F) (hb : B ∈ F) : ¬R A B := by
  intro hr
  have hp := card_pos.mpr (show (bad F A).Nonempty from ⟨B, mem_filter.mpr ⟨hb,hr⟩⟩)
  rw [remove_missing ha] at h
  omega

def Covers (F : Family) (A B : Block) := ∀ X ∈ (F.erase A).erase B,
    ∀ Y ∈ (F.erase A).erase B, ¬R X Y
theorem end_cover (h : missing (F.erase A) ≤ 2)
    (hb : B ∈ F.erase A) (hc : C ∈ F.erase A) (hr : R B C) : Covers F A B := by
  have hp := card_pos.mpr (show (bad (F.erase A) B).Nonempty from
    ⟨C, mem_filter.mpr ⟨hc,hr⟩⟩)
  rw [remove_missing hb] at h
  have he : missing ((F.erase A).erase B) = 0 := by omega
  exact fun _ hx _ hy => no_edge he hx hy

def PathCover (F : Family) := ∃ T ⊆ F, T.card = 3 ∧
    (∀ A ∈ F \ T, ∀ B ∈ F \ T, ¬ R A B) ∧
    ∃ A ∈ T, ∃ B ∈ T, ∃ C ∈ T, B ≠ C ∧ L F A B ∧ L F A C

theorem mkPath (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hbc : B ≠ C)
    (hab : L F A B) (hac : L F A C)
    (h : ∀ X ∈ F, X ≠ A → X ≠ B → X ≠ C →
      ∀ Y ∈ F, Y ≠ A → Y ≠ B → Y ≠ C → ¬R X Y) : PathCover F := by
  have han : A ∉ ({B,C} : Family) := by simp [hab.1,hac.1]
  refine ⟨{A,B,C},insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),
    by rw [card_insert_of_notMem han,card_pair hbc],?_,
    A,by simp,B,by simp,C,by simp,hbc,hab,hac⟩
  intro X hx Y hy
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hx hy
  exact h X hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 Y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2

theorem add_neighbor (ha : A ∈ F) (hb : B ∈ good F A)
    (hbig : 2 ≤ (good F A).card) (hc : Covers F A B) : PathCover F := by
  have hp : 0 < ((good F A).erase B).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨C,hC⟩ := card_pos.mp hp
  obtain ⟨hcb,hC⟩ := mem_erase.mp hC
  obtain ⟨hbF,hab⟩ := mem_filter.mp hb
  obtain ⟨hcF,hac⟩ := mem_filter.mp hC
  apply mkPath ha hbF hcF hcb.symm hab hac
  intro X hx xa xb _ Y hy ya yb _
  exact hc X (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩)
    Y (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,hy⟩⟩)

theorem common_neighbor (ha : A ∈ F) (hb : B ∈ F) (hne : A ≠ B)
    (hc : Covers F A B) (h : 0 < (good F A ∩ good F B).card) : PathCover F := by
  obtain ⟨C,hC⟩ := card_pos.mp h
  obtain ⟨hCA,hCB⟩ := mem_inter.mp hC
  obtain ⟨hcF,hac⟩ := mem_filter.mp hCA
  apply mkPath hcF ha hb hne (ls hac) (ls (mem_filter.mp hCB).2)
  intro X hx _ xa xb Y hy _ ya yb
  exact hc X (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩)
    Y (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,hy⟩⟩)

end E8
end
end Kurz
