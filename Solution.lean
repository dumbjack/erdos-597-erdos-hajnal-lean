module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Erdős Problem 597 (Erdős–Hajnal Variant): Proof

Proves `Erdos597.erdos_597.variants.erdos_hajnal`:
$$\omega_1^2 \to (\omega_1 \cdot \omega, 3)^2$$
in ZFC, using:
1. Uncountable red-clique extraction (`ω₁ → (ω₁, 3)²`) inside each row $R_\alpha$.
2. Finiteness of the set of rows $F(x)$ where a vertex $x$ has uncountably many blue neighbors
   (otherwise $N_B(x)$ is a red clique of order type $\omega_1 \cdot \omega$).
3. Two applications of the $\Delta$-system lemma for finite subsets of $\omega_1$ to obtain
   an increasing $\omega$-sequence of rows $\alpha_0 < \alpha_1 < \cdots$ and uncountable
   subsets $V_m \subseteq R_{\alpha_m}$ such that every vertex in $\bigcup_m V_m$ has only
   countably many blue neighbors in every $V_n$.
4. Simultaneous transfinite recursion of length $\omega_1$ (with inner $\omega$-recursion)
   building a red clique of order type $\omega_1 \cdot \omega$.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/--
This proposition asserts the ordinal Ramsey property `α → (β, c)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β`.
* There is a blue clique of cardinality `c`.
-/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  -- For any 2-coloring of `α`,
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    -- either there is a red `K_β`
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
   -- or there is a blue `K_c`.
    ∃ s, blue.IsClique s ∧ #s = c

namespace Erdos597

private abbrev Ω : Type u := (ω_ 1 : Ordinal.{u}).ToType

private lemma card_omega1_toType : #(Ω.{u}) = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private lemma not_countable_omega1 : ¬ Countable (Ω.{u}) := by
  intro h
  have hle : #(Ω.{u}) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [card_omega1_toType] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

private lemma countable_Iio_omega1 (x : Ω.{u}) : ({y : Ω.{u} | y < x}).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
  let pseg : PrincipalSeg ((· < ·) : {y : Ω.{u} | y < x} → _ → Prop) ((· < ·) : Ω.{u} → _ → Prop) :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl
      top := x
      mem_range_iff_rel' := fun b => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨b, h⟩, rfl⟩⟩ }
  have hlt : typeLT ({y : Ω.{u} | y < x}) < (ω_ 1 : Ordinal.{u}) := by
    have h1 : typeLT ({y : Ω.{u} | y < x}) < typeLT (Ω.{u}) :=
      Ordinal.type_lt_iff.mpr ⟨pseg⟩
    rwa [Ordinal.type_toType] at h1
  have hlt' : typeLT ({y : Ω.{u} | y < x}) < (ℵ_ 1 : Cardinal.{u}).ord :=
    lt_of_lt_of_eq hlt (Cardinal.ord_aleph 1).symm
  have hcard : #(↑({y : Ω.{u} | y < x})) = (typeLT ({y : Ω.{u} | y < x})).card := by
    rw [Ordinal.card_type]
  rw [hcard]
  exact Cardinal.lt_ord.mp hlt'

private lemma typeLT_of_not_countable {S : Set (Ω.{u})} (hS : ¬ S.Countable) :
    typeLT S = (ω_ 1 : Ordinal.{u}) := by
  apply le_antisymm
  · have h1 : typeLT S ≤ typeLT (Ω.{u}) :=
      Ordinal.type_le_iff'.mpr ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩
    rwa [Ordinal.type_toType] at h1
  · by_contra hlt
    push Not at hlt
    have hlt' : typeLT S < (ℵ_ 1 : Cardinal.{u}).ord :=
      lt_of_lt_of_eq hlt (Cardinal.ord_aleph 1).symm
    have hcard : #S < ℵ_ 1 := by
      rw [← Ordinal.card_type (r := (· < · : S → S → Prop))]
      exact Cardinal.lt_ord.mp hlt'
    rw [Cardinal.lt_aleph_one_iff, Cardinal.le_aleph0_iff_set_countable] at hcard
    exact hS hcard

private lemma exists_not_mem_of_not_countable {α : Type u} {S T : Set α}
    (hS : ¬ S.Countable) (hT : T.Countable) : ∃ x ∈ S, x ∉ T := by
  by_contra h
  push Not at h
  exact hS (hT.mono h)

private lemma not_countable_diff_countable {α : Type u} {S T : Set α}
    (hS : ¬ S.Countable) (hT : T.Countable) : ¬ (S \ T).Countable := by
  classical
  intro hdiff
  apply hS
  have hsub : S ⊆ (S \ T) ∪ T := fun x hx =>
    if hxT : x ∈ T then Or.inr hxT else Or.inl ⟨hx, hxT⟩
  exact (hdiff.union hT).mono hsub

private lemma not_countable_of_injective_omega1 {α : Type u} {f : Ω.{u} → α}
    (hf : Function.Injective f) : ¬ (Set.range f).Countable := by
  intro h
  have : Countable (Ω.{u}) := by
    have : Countable (Set.range f) := h.to_subtype
    exact Function.Injective.countable (f := fun x => (⟨f x, ⟨x, rfl⟩⟩ : Set.range f))
      (fun a b hab => hf (congrArg Subtype.val hab))
  exact not_countable_omega1 this

/-- Order isomorphism between `((ω_ 1) ^ 2).ToType` and `Lex (Ω × Ω)`. -/
private noncomputable def sqIsoLex :
    (((ω_ 1 : Ordinal.{u}) ^ (2 : ℕ)).ToType) ≃o Lex (Ω.{u} × Ω.{u}) := by
  have htype : typeLT (Lex (Ω.{u} × Ω.{u})) = (ω_ 1 : Ordinal.{u}) ^ (2 : ℕ) := by
    rw [pow_two]
    change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType]
  have h1 : Ordinal.type ((· < ·) : (((ω_ 1 : Ordinal.{u}) ^ (2 : ℕ)).ToType) → _ → Prop) =
      Ordinal.type ((· < ·) : Lex (Ω.{u} × Ω.{u}) → _ → Prop) := by
    rw [Ordinal.type_toType, htype]
  exact OrderIso.ofRelIsoLT (Ordinal.type_eq.mp h1).some

/-- Order type of `⋃ n : ℕ, {α n} × K n` in `Lex (Ω × Ω)` when `α` is strictly increasing
and each `K n` is uncountable. -/
private lemma typeLT_union_rows {α : ℕ → Ω.{u}} (hα : StrictMono α)
    {K : ℕ → Set (Ω.{u})} (hK : ∀ n, ¬ (K n).Countable) :
    typeLT ({p : Lex (Ω.{u} × Ω.{u}) | ∃ n : ℕ, (ofLex p).1 = α n ∧ (ofLex p).2 ∈ K n}) =
      (ω_ 1 : Ordinal.{u}) * ω := by
  set S : Set (Lex (Ω.{u} × Ω.{u})) :=
    {p | ∃ n : ℕ, (ofLex p).1 = α n ∧ (ofLex p).2 ∈ K n}
  have eK : ∀ n : ℕ, Ω.{u} ≃o K n := fun n => by
    have h1 : Ordinal.type ((· < ·) : Ω.{u} → Ω.{u} → Prop) =
        Ordinal.type ((· < ·) : K n → K n → Prop) := by
      rw [Ordinal.type_toType, typeLT_of_not_countable (hK n)]
    exact OrderIso.ofRelIsoLT (Ordinal.type_eq.mp h1).some
  let f : Lex (ULift.{u} ℕ × Ω.{u}) → S := fun q =>
    ⟨toLex (α (ofLex q).1.down, (eK (ofLex q).1.down (ofLex q).2).1),
      (ofLex q).1.down, rfl, (eK (ofLex q).1.down (ofLex q).2).2⟩
  have hf_lt : ∀ a b : Lex (ULift.{u} ℕ × Ω.{u}), f a < f b ↔ a < b := by
    intro a b
    rcases a with ⟨⟨na⟩, xa⟩
    rcases b with ⟨⟨nb⟩, xb⟩
    change Prod.Lex (· < ·) (· < ·) (α na, (eK na xa).1) (α nb, (eK nb xb).1) ↔
      Prod.Lex (· < ·) (· < ·) (ULift.up na, xa) (ULift.up nb, xb)
    simp only [Prod.lex_def]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl (hα.lt_iff_lt.mp h)
      · have hnab : na = nb := hα.injective heq
        subst hnab
        right
        refine ⟨rfl, (eK na).lt_iff_lt.mp hlt⟩
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl (hα h)
      · have hnab : na = nb := congrArg ULift.down heq
        subst hnab
        right
        refine ⟨rfl, (eK na).lt_iff_lt.mpr hlt⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨p, n, hn, hp⟩
    refine ⟨toLex (ULift.up n, (eK n).symm ⟨(ofLex p).2, hp⟩), ?_⟩
    apply Subtype.ext
    change toLex (α n, (eK n ((eK n).symm ⟨(ofLex p).2, hp⟩)).1) = p
    simp only [OrderIso.apply_symm_apply]
    rw [← hn]
    rfl
  let iso : Lex (ULift.{u} ℕ × Ω.{u}) ≃o S :=
    OrderIso.ofRelIsoLT (RelIso.ofSurjective ⟨⟨f, fun a b hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd ((hf_lt a b).mpr h) (hab ▸ lt_irrefl _)
      · rfl
      · exact absurd ((hf_lt b a).mpr h) (hab ▸ lt_irrefl _)⟩, hf_lt _ _⟩ hf_surj)
  have hS_eq : typeLT S = typeLT (Lex (ULift.{u} ℕ × Ω.{u})) :=
    (Ordinal.type_eq.mpr ⟨iso.toRelIsoLT⟩).symm
  rw [hS_eq]
  change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
  rw [Ordinal.type_prod_lex, Ordinal.type_toType]
  have hnat : Ordinal.type ((· < ·) : ULift.{u} ℕ → ULift.{u} ℕ → Prop) = (ω : Ordinal.{u}) := by
    simp [Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [hnat]

/-- Lemma A (`ω₁ → (ω₁, 3)²`): any uncountable subset of a vertex set with complementary
`red`/`blue` graphs where `blue` is triangle-free contains an uncountable `red` clique. -/
private lemma exists_uncountable_red_clique {V : Type u} {red blue : SimpleGraph V}
    (hcompl : IsCompl red blue) (htf : blue.CliqueFree 3)
    {S : Set V} (hS : ¬ S.Countable) :
    ∃ C ⊆ S, ¬ C.Countable ∧ red.IsClique C := by
  classical
  have hred_of_not_blue : ∀ {x y : V}, x ≠ y → ¬ blue.Adj x y → red.Adj x y := by
    intro x y hne hnb
    have htop : (red ⊔ blue).Adj x y := by
      rw [hcompl.sup_eq_top]
      exact hne
    exact htop.resolve_right hnb
  by_cases hbig : ∃ x ∈ S, ¬ (S ∩ {y | blue.Adj x y}).Countable
  · rcases hbig with ⟨x, hxS, hnb⟩
    refine ⟨S ∩ {y | blue.Adj x y}, Set.inter_subset_left, hnb, ?_⟩
    intro y hy z hz hyz
    apply hred_of_not_blue hyz
    intro hbyz
    have h3 : blue.IsNClique 3 ({x, y, z} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hy.2
        · exact hz.2
        · exact hy.2.symm
        · exact absurd rfl hab
        · exact hbyz
        · exact hz.2.symm
        · exact hbyz.symm
        · exact absurd rfl hab
      · have hxy : x ≠ y := hy.2.ne
        have hxz : x ≠ z := hz.2.ne
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hxy, hxz]
    exact htf ({x, y, z} : Finset V) h3
  · push Not at hbig
    let f : Ω.{u} → V := WellFounded.fix (wellFounded_lt (α := Ω.{u})) fun ξ rec =>
      let prev : Set V := Set.range (fun η : {η : Ω.{u} // η < ξ} => rec η.1 η.2)
      let bad : Set V := prev ∪ ⋃ (η : {η : Ω.{u} // η < ξ}),
        (S ∩ {y | blue.Adj (rec η.1 η.2) y})
      if h : ∃ y ∈ S, y ∉ bad then h.choose else Classical.choice (by
        rcases exists_not_mem_of_not_countable hS Set.countable_empty with ⟨x, _, _⟩
        exact ⟨x⟩)
    have hf_spec : ∀ ξ : Ω.{u},
        f ξ ∈ S ∧
        (∀ η < ξ, f ξ ≠ f η) ∧
        (∀ η < ξ, ¬ blue.Adj (f η) (f ξ)) := by
      intro ξ
      induction ξ using WellFounded.induction (wellFounded_lt (α := Ω.{u})) with
      | h ξ ih =>
        have hdom_cnt : Countable {η : Ω.{u} // η < ξ} :=
          (countable_Iio_omega1 ξ).to_subtype
        let prev : Set V := Set.range (fun η : {η : Ω.{u} // η < ξ} => f η.1)
        let bad : Set V := prev ∪ ⋃ (η : {η : Ω.{u} // η < ξ}),
          (S ∩ {y | blue.Adj (f η.1) y})
        have hbad_cnt : bad.Countable := by
          refine (Set.countable_range _).union (Set.countable_iUnion fun η => ?_)
          exact hbig (f η.1) (ih η.1 η.2).1
        have hex : ∃ y ∈ S, y ∉ bad := exists_not_mem_of_not_countable hS hbad_cnt
        have hfeq : f ξ = hex.choose := by
          rw [show f ξ = _ from WellFounded.fix_eq _ _ ξ]
          dsimp only
          rw [dite_eq_left hex]
        rw [hfeq]
        rcases hex.choose_spec with ⟨hyS, hybad⟩
        refine ⟨hyS, fun η hη => ?_, fun η hη hba => ?_⟩
        · intro heq
          exact hybad (Or.inl ⟨⟨η, hη⟩, heq.symm⟩)
        · exact hybad (Or.inr (Set.mem_iUnion.mpr ⟨⟨η, hη⟩, hyS, hba⟩))
    have hf_inj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab.symm ((hf_spec b).2.1 a h)
      · rfl
      · exact absurd hab ((hf_spec a).2.1 b h)
    refine ⟨Set.range f, ?_, not_countable_of_injective_omega1 hf_inj, ?_⟩
    · rintro _ ⟨ξ, rfl⟩
      exact (hf_spec ξ).1
    · rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩ hne
      rcases lt_trichotomy ξ₁ ξ₂ with h | rfl | h
      · exact hred_of_not_blue hne ((hf_spec ξ₂).2.2 ξ₁ h)
      · exact absurd rfl hne
      · exact (hred_of_not_blue hne.symm ((hf_spec ξ₁).2.2 ξ₂ h)).symm

/-- Lemma B (Δ-System Lemma for uncountable families of uniform-size finite sets). -/
private lemma delta_system_uniform {α I : Type u} [DecidableEq α] :
    ∀ k : ℕ, ∀ (S : Set I), ¬ S.Countable → ∀ (A : I → Finset α),
      (∀ i ∈ S, (A i).card = k) →
      ∃ (J : Set I) (r : Finset α), J ⊆ S ∧ ¬ J.Countable ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → A i ∩ A j = r := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS A hcard
    refine ⟨S, ∅, Set.Subset.rfl, hS, fun i hi j hj _ => ?_⟩
    have hi0 : A i = ∅ := Finset.card_eq_zero.mp (hcard i hi)
    rw [hi0, Finset.empty_inter]
  | succ k ih =>
    intro S hS A hcard
    by_cases hfreq : ∃ x : α, ¬ ({i ∈ S | x ∈ A i}).Countable
    · rcases hfreq with ⟨x, hx⟩
      let S' : Set I := {i ∈ S | x ∈ A i}
      let B : I → Finset α := fun i => (A i).erase x
      have hBcard : ∀ i ∈ S', (B i).card = k := by
        intro i ⟨hiS, hxi⟩
        rw [Finset.card_erase_of_mem hxi, hcard i hiS]
        omega
      rcases ih S' hx B hBcard with ⟨J, r', hJS', hJcnt, hJdelta⟩
      refine ⟨J, insert x r', hJS'.trans (fun _ h => h.1), hJcnt, fun i hi j hj hij => ?_⟩
      have hxi : x ∈ A i := (hJS' hi).2
      have hxj : x ∈ A j := (hJS' hj).2
      have hBij : (A i).erase x ∩ (A j).erase x = r' := hJdelta i hi j hj hij
      ext y
      by_cases hyx : y = x
      · subst hyx
        simp [hxi, hxj]
      · have hyB : y ∈ (A i).erase x ∩ (A j).erase x ↔ y ∈ r' := by rw [hBij]
        simp only [Finset.mem_inter, Finset.mem_erase, hyx, ne_eq, not_false_eq_true,
          true_and] at hyB
        simp [hyx, hyB]
    · push Not at hfreq
      let f : Ω.{u} → I := WellFounded.fix (wellFounded_lt (α := Ω.{u})) fun ξ rec =>
        let prev : Set I := Set.range (fun η : {η : Ω.{u} // η < ξ} => rec η.1 η.2)
        let used : Set α := ⋃ (η : {η : Ω.{u} // η < ξ}), (A (rec η.1 η.2) : Set α)
        let bad : Set I := prev ∪ {i ∈ S | ∃ x ∈ used, x ∈ A i}
        if h : ∃ i ∈ S, i ∉ bad then h.choose else Classical.choice (by
          rcases exists_not_mem_of_not_countable hS Set.countable_empty with ⟨i, _, _⟩
          exact ⟨i⟩)
      have hf_spec : ∀ ξ : Ω.{u},
          f ξ ∈ S ∧
          (∀ η < ξ, f ξ ≠ f η) ∧
          (∀ η < ξ, Disjoint (A (f η)) (A (f ξ))) := by
        intro ξ
        induction ξ using WellFounded.induction (wellFounded_lt (α := Ω.{u})) with
        | h ξ ih =>
          have hdom_cnt : Countable {η : Ω.{u} // η < ξ} :=
            (countable_Iio_omega1 ξ).to_subtype
          let prev : Set I := Set.range (fun η : {η : Ω.{u} // η < ξ} => f η.1)
          let used : Set α := ⋃ (η : {η : Ω.{u} // η < ξ}), (A (f η.1) : Set α)
          have hused_cnt : used.Countable :=
            Set.countable_iUnion fun η => (A (f η.1)).countable_toSet
          let bad : Set I := prev ∪ {i ∈ S | ∃ x ∈ used, x ∈ A i}
          have hbad_cnt : bad.Countable := by
            refine (Set.countable_range _).union ?_
            have hsub : {i ∈ S | ∃ x ∈ used, x ∈ A i} ⊆
                ⋃ x : used, {i ∈ S | x.1 ∈ A i} := by
              rintro i ⟨hiS, x, hxu, hxi⟩
              exact Set.mem_iUnion.mpr ⟨⟨x, hxu⟩, hiS, hxi⟩
            have : Countable used := hused_cnt.to_subtype
            exact (Set.countable_iUnion fun (x : used) => hfreq x.1).mono hsub
          have hex : ∃ i ∈ S, i ∉ bad := exists_not_mem_of_not_countable hS hbad_cnt
          have hfeq : f ξ = hex.choose := by
            rw [show f ξ = _ from WellFounded.fix_eq _ _ ξ]
            dsimp only
            rw [dite_eq_left hex]
          rw [hfeq]
          rcases hex.choose_spec with ⟨hiS, hibad⟩
          refine ⟨hiS, fun η hη => ?_, fun η hη => ?_⟩
          · intro heq
            exact hibad (Or.inl ⟨⟨η, hη⟩, heq.symm⟩)
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact hibad (Or.inr ⟨hiS, x, Set.mem_iUnion.mpr ⟨⟨η, hη⟩, hx1⟩, hx2⟩)
      have hf_inj : Function.Injective f := by
        intro a b hab
        rcases lt_trichotomy a b with h | rfl | h
        · exact absurd hab.symm ((hf_spec b).2.1 a h)
        · rfl
        · exact absurd hab ((hf_spec a).2.1 b h)
      refine ⟨Set.range f, ∅, ?_, not_countable_of_injective_omega1 hf_inj, ?_⟩
      · rintro _ ⟨ξ, rfl⟩
        exact (hf_spec ξ).1
      · rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩ hne
        rcases lt_trichotomy ξ₁ ξ₂ with h | rfl | h
        · exact Finset.disjoint_iff_inter_eq_empty.mp ((hf_spec ξ₂).2.2 ξ₁ h)
        · exact absurd rfl hne
        · exact Finset.disjoint_iff_inter_eq_empty.mp ((hf_spec ξ₁).2.2 ξ₂ h).symm

/-- Δ-System Lemma for any uncountable family of finite sets. -/
private lemma delta_system {α I : Type u} [DecidableEq α] {S : Set I} (hS : ¬ S.Countable)
    (A : I → Finset α) :
    ∃ (J : Set I) (r : Finset α), J ⊆ S ∧ ¬ J.Countable ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → A i ∩ A j = r := by
  have hexk : ∃ k : ℕ, ¬ ({i ∈ S | (A i).card = k}).Countable := by
    by_contra h
    push Not at h
    apply hS
    have hsub : S ⊆ ⋃ k : ℕ, {i ∈ S | (A i).card = k} := fun i hi =>
      Set.mem_iUnion.mpr ⟨(A i).card, hi, rfl⟩
    exact (Set.countable_iUnion h).mono hsub
  rcases hexk with ⟨k, hk⟩
  rcases delta_system_uniform k {i ∈ S | (A i).card = k} hk A (fun _ h => h.2) with
    ⟨J, r, hJsub, hJcnt, hJdelta⟩
  exact ⟨J, r, hJsub.trans (fun _ h => h.1), hJcnt, hJdelta⟩

/-- Extract a strictly increasing sequence from an infinite subset of a well-ordered type. -/
private lemma exists_strictMono_of_infinite {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {S : Set α} (hS : S.Infinite) : ∃ f : ℕ → α, StrictMono f ∧ ∀ n, f n ∈ S := by
  let aux : ℕ → α := WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    let used : Set α := Set.range (fun k : Fin n => rec k.1 k.2)
    have hne : (S \ used).Nonempty := (hS.sdiff (Set.finite_range _)).nonempty
    (wellFounded_lt (α := α)).min (S \ used) hne
  have haux_mem_diff : ∀ n : ℕ, aux n ∈ S \ Set.range (fun k : Fin n => aux k.1) := by
    intro n
    rw [show aux n = _ from WellFounded.fix_eq _ _ n]
    exact (wellFounded_lt (α := α)).min_mem _ _
  have haux_mem : ∀ n, aux n ∈ S := fun n => (haux_mem_diff n).1
  have haux_not_mem : ∀ {k n : ℕ}, k < n → aux n ≠ aux k := by
    intro k n hkn heq
    exact (haux_mem_diff n).2 ⟨⟨k, hkn⟩, heq.symm⟩
  have haux_strict : StrictMono aux := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hne : aux (n + 1) ≠ aux n := haux_not_mem (Nat.lt_succ_self n)
    have hle : aux n ≤ aux (n + 1) := by
      by_contra hlt
      push Not at hlt
      have hmem_n : aux (n + 1) ∈ S \ Set.range (fun k : Fin n => aux k.1) := by
        refine ⟨haux_mem (n + 1), ?_⟩
        rintro ⟨⟨j, hjn⟩, hj⟩
        exact haux_not_mem (Nat.lt_succ_of_lt hjn) hj.symm
      rw [show aux n = _ from WellFounded.fix_eq _ _ n] at hlt
      exact (wellFounded_lt (α := α)).not_lt_min _ hmem_n hlt
    exact lt_of_le_of_ne hle hne.symm
  exact ⟨aux, haux_strict, haux_mem⟩

/--
Erdős and Hajnal proved that $\omega_1^2 \to (\omega_1 \omega, 3)^2$: in every red/blue
colouring of the edges of the complete graph on $\omega_1^2$ there is either a red clique
of order type $\omega_1 \cdot \omega$ or a blue triangle.
-/
theorem erdos_597.variants.erdos_hajnal :
    OrdinalCardinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) 3 := by
  classical
  intro red0 blue0 hcompl0
  -- Transfer the graphs along `sqIsoLex` to `V := Lex (Ω × Ω)`.
  let e := sqIsoLex
  let V := Lex (Ω × Ω)
  let red : SimpleGraph V := red0.comap e.symm
  let blue : SimpleGraph V := blue0.comap e.symm
  have hcompl : IsCompl red blue := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, SimpleGraph.ext_iff]
      funext x y
      apply propext
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hrx hbx
      have hbot : (red0 ⊓ blue0).Adj (e.symm x) (e.symm y) := ⟨hrx, hbx⟩
      rw [hcompl0.inf_eq_bot] at hbot
      exact hbot
    · rw [codisjoint_iff, SimpleGraph.ext_iff]
      funext x y
      apply propext
      simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj]
      constructor
      · rintro (h | h) <;> exact h.ne
      · intro hxy
        have htop : (red0 ⊔ blue0).Adj (e.symm x) (e.symm y) := by
          rw [hcompl0.sup_eq_top]
          exact e.symm.injective.ne hxy
        exact htop
  -- Reduce to proving the statement on `V`.
  suffices hV : (∃ s : Set V, red.IsClique s ∧ typeLT s = (ω_ 1) * ω) ∨
      (∃ s : Set V, blue.IsClique s ∧ #s = 3) by
    rcases hV with ⟨s, hs_cl, hs_tp⟩ | ⟨s, hs_cl, hs_card⟩
    · left
      refine ⟨e.symm '' s, ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hs_cl ha hb (fun h => hab (congrArg e.symm h))
      · have hiso : s ≃o (e.symm '' s) :=
          OrderIso.ofRelIsoLT (RelIso.ofSurjective
            ⟨⟨fun a => ⟨e.symm a.1, a.1, a.2, rfl⟩,
              fun a b hab => Subtype.ext (e.symm.injective (congrArg Subtype.val hab))⟩,
              fun {a b} => e.symm.lt_iff_lt⟩
            (fun ⟨_, a, ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩))
        rw [← hs_tp]
        exact (Ordinal.type_eq.mpr ⟨hiso.toRelIsoLT⟩).symm
    · right
      refine ⟨e.symm '' s, ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hs_cl ha hb (fun h => hab (congrArg e.symm h))
      · rw [Cardinal.mk_image_eq e.symm.injective, hs_card]
  -- If `blue` contains a triangle, we are done on the right.
  by_cases htri : ¬ blue.CliqueFree 3
  · right
    rw [SimpleGraph.CliqueFree] at htri
    push Not at htri
    rcases htri with ⟨t, ht_cl, ht_card⟩
    refine ⟨(t : Set V), ht_cl, ?_⟩
    simp [ht_card]
  push Not at htri
  left
  by_contra hno_red
  have hred_of_not_blue : ∀ {x y : V}, x ≠ y → ¬ blue.Adj x y → red.Adj x y := by
    intro x y hne hnb
    have htop : (red ⊔ blue).Adj x y := by
      rw [hcompl.sup_eq_top]
      exact hne
    exact htop.resolve_right hnb
  -- Step 1: In each row `α : Ω`, pick an uncountable red clique `C α ⊆ Ω`.
  have hC_ex : ∀ α : Ω, ∃ C : Set Ω, ¬ C.Countable ∧
      red.IsClique {p : V | (ofLex p).1 = α ∧ (ofLex p).2 ∈ C} := by
    intro α
    let row : Set V := Set.range (fun β : Ω => toLex (α, β))
    have hrow_cnt : ¬ row.Countable :=
      not_countable_of_injective_omega1 (fun a b hab => by
        have := congrArg (fun p : V => (ofLex p).2) hab
        simpa using this)
    rcases exists_uncountable_red_clique hcompl htri hrow_cnt with ⟨C0, hC0sub, hC0cnt, hC0cl⟩
    let C : Set Ω := {β : Ω | toLex (α, β) ∈ C0}
    have hCeq : {p : V | (ofLex p).1 = α ∧ (ofLex p).2 ∈ C} = C0 := by
      ext p
      constructor
      · rintro ⟨hp1, hp2⟩
        change toLex (α, (ofLex p).2) ∈ C0 at hp2
        have : toLex (α, (ofLex p).2) = p := by
          rw [← hp1]; rfl
        rwa [← this]
      · intro hp
        rcases hC0sub hp with ⟨β, hβ⟩
        subst hβ
        exact ⟨rfl, hp⟩
    refine ⟨C, ?_, hCeq ▸ hC0cl⟩
    intro hCcnt
    apply hC0cnt
    rw [← hCeq]
    have hsub : {p : V | (ofLex p).1 = α ∧ (ofLex p).2 ∈ C} ⊆
        (fun β => toLex (α, β)) '' C := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨(ofLex p).2, hp2, by rw [← hp1]; rfl⟩
    exact (hCcnt.image _).mono hsub
  choose C hC_cnt hC_cl using hC_ex
  -- Step 2: For each `x : V`, the set `F_set x` of rows `α` where `x` has uncountably many
  -- blue neighbors in `C α` is FINITE (else `N_B(x)` gives a red clique of type `ω_1 * ω`).
  let F_set : V → Set Ω := fun x =>
    {α : Ω | ¬ ({β ∈ C α | blue.Adj x (toLex (α, β))}).Countable}
  have hF_fin : ∀ x : V, (F_set x).Finite := by
    intro x
    by_contra hinf
    rcases exists_strictMono_of_infinite hinf with ⟨α, hα_mono, hα_mem⟩
    let K : ℕ → Set Ω := fun n => {β ∈ C (α n) | blue.Adj x (toLex (α n, β))}
    have hK_cnt : ∀ n, ¬ (K n).Countable := fun n => hα_mem n
    let S : Set V := {p : V | ∃ n : ℕ, (ofLex p).1 = α n ∧ (ofLex p).2 ∈ K n}
    have hS_cl : red.IsClique S := by
      rintro p ⟨np, hp1, hp2⟩ q ⟨nq, hq1, hq2⟩ hpq
      apply hred_of_not_blue hpq
      intro hbpq
      have hxp : blue.Adj x p := by
        have := hp2.2
        have hp_eq : toLex (α np, (ofLex p).2) = p := by rw [← hp1]; rfl
        rwa [hp_eq] at this
      have hxq : blue.Adj x q := by
        have := hq2.2
        have hq_eq : toLex (α nq, (ofLex q).2) = q := by rw [← hq1]; rfl
        rwa [hq_eq] at this
      have h3 : blue.IsNClique 3 ({x, p, q} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact hxp
          · exact hxq
          · exact hxp.symm
          · exact absurd rfl hab
          · exact hbpq
          · exact hxq.symm
          · exact hbpq.symm
          · exact absurd rfl hab
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hpq]
          · simp [hxp.ne, hxq.ne]
      exact htri ({x, p, q} : Finset V) h3
    exact hno_red ⟨S, hS_cl, typeLT_union_rows hα_mono hK_cnt⟩
  let F : V → Finset Ω := fun x => (hF_fin x).toFinset
  have hF_mem : ∀ x α, α ∈ F x ↔ ¬ ({β ∈ C α | blue.Adj x (toLex (α, β))}).Countable := by
    intro x α
    simp [F, F_set]
  -- Step 3a: For each row `α`, apply Δ-system lemma to `{F (α, β) | β ∈ C α}`.
  have hU_ex : ∀ α : Ω, ∃ (U : Set Ω) (r : Finset Ω),
      U ⊆ C α ∧ ¬ U.Countable ∧ α ∉ r ∧
      ∀ β₁ ∈ U, ∀ β₂ ∈ U, β₁ ≠ β₂ → F (toLex (α, β₁)) ∩ F (toLex (α, β₂)) = r := by
    intro α
    rcases delta_system (hC_cnt α) (fun β => F (toLex (α, β))) with ⟨U, r, hUsub, hUcnt, hUdelta⟩
    have hα_not_r : α ∉ r := by
      rcases exists_not_mem_of_not_countable hUcnt Set.countable_empty with ⟨β₁, hβ₁, _⟩
      rcases exists_not_mem_of_not_countable hUcnt (Set.countable_singleton β₁) with ⟨β₂, hβ₂, hne⟩
      have hne' : β₁ ≠ β₂ := fun h => hne h.symm
      rw [← hUdelta β₁ hβ₁ β₂ hβ₂ hne']
      intro hmem
      have h1 : α ∈ F (toLex (α, β₁)) := (Finset.mem_inter.mp hmem).1
      rw [hF_mem] at h1
      apply h1
      have hempty : {β ∈ C α | blue.Adj (toLex (α, β₁)) (toLex (α, β))} = ∅ := by
        ext β
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hβC hbadj
        have hne_p : (toLex (α, β₁) : V) ≠ toLex (α, β) := hbadj.ne
        have hradj : red.Adj (toLex (α, β₁)) (toLex (α, β)) :=
          hC_cl α (show (ofLex (toLex (α, β₁))).1 = α ∧ (ofLex (toLex (α, β₁))).2 ∈ C α
            from ⟨rfl, hUsub hβ₁⟩) ⟨rfl, hβC⟩ hne_p
        have hbot : (red ⊓ blue).Adj (toLex (α, β₁)) (toLex (α, β)) := ⟨hradj, hbadj⟩
        rw [hcompl.inf_eq_bot] at hbot
        exact hbot
      rw [hempty]
      exact Set.countable_empty
    exact ⟨U, r, hUsub, hUcnt, hα_not_r, hUdelta⟩
  choose U r hU_sub hU_cnt hr_self hU_delta using hU_ex
  -- Step 3b: Apply Δ-system lemma to `{r α | α : Ω}`.
  have huniv_cnt : ¬ (Set.univ : Set Ω).Countable := by
    intro h
    have : Countable (Set.univ : Set Ω) := h.to_subtype
    exact not_countable_omega1 (Countable.of_equiv _ (Equiv.Set.univ Ω))
  rcases delta_system huniv_cnt r with ⟨W, R, _, hW_cnt, hW_delta⟩
  let W' : Set Ω := W \ (R : Set Ω)
  have hW'_cnt : ¬ W'.Countable := not_countable_diff_countable hW_cnt R.countable_toSet
  have hW'_uniq : ∀ γ ∈ W', ∀ α₁ ∈ W', ∀ α₂ ∈ W', γ ∈ r α₁ → γ ∈ r α₂ → α₁ = α₂ := by
    intro γ hγ α₁ hα₁ α₂ hα₂ h1 h2
    by_contra hne
    have hmem : γ ∈ r α₁ ∩ r α₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hW_delta α₁ hα₁.1 α₂ hα₂.1 hne] at hmem
    exact hγ.2 hmem
  -- Step 3c: Build a strictly increasing sequence `α : ℕ → Ω` in `W'` with `α n ∉ r (α m)`.
  let α : ℕ → Ω := WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    let bad : Set Ω :=
      (⋃ k : Fin n, {y : Ω | y ≤ rec k.1 k.2}) ∪
      (⋃ k : Fin n, (r (rec k.1 k.2) : Set Ω)) ∪
      (⋃ k : Fin n, {y ∈ W' | rec k.1 k.2 ∈ r y})
    if h : ∃ y ∈ W', y ∉ bad then h.choose else Classical.choice (by
      rcases exists_not_mem_of_not_countable hW'_cnt Set.countable_empty with ⟨y, _, _⟩
      exact ⟨y⟩)
  have hα_spec : ∀ n : ℕ,
      α n ∈ W' ∧
      (∀ k < n, α k < α n) ∧
      (∀ k < n, α n ∉ r (α k)) ∧
      (∀ k < n, α k ∉ r (α n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let bad : Set Ω :=
        (⋃ k : Fin n, {y : Ω | y ≤ α k.1}) ∪
        (⋃ k : Fin n, (r (α k.1) : Set Ω)) ∪
        (⋃ k : Fin n, {y ∈ W' | α k.1 ∈ r y})
      have hbad_cnt : bad.Countable := by
        refine ((Set.countable_iUnion fun k : Fin n => ?_).union
          (Set.countable_iUnion fun k : Fin n => (r (α k.1)).countable_toSet)).union
          (Set.countable_iUnion fun k : Fin n => ?_)
        · have hsub : {y : Ω | y ≤ α k.1} ⊆ {y : Ω | y < α k.1} ∪ {α k.1} := by
            intro y hy
            rcases lt_or_eq_of_le (show y ≤ α k.1 from hy) with h | rfl
            · exact Or.inl h
            · exact Or.inr rfl
          exact ((countable_Iio_omega1 (α k.1)).union (Set.countable_singleton _)).mono hsub
        · apply Set.Subsingleton.countable
          intro y₁ hy₁ y₂ hy₂
          exact hW'_uniq (α k.1) (ih k.1 k.2).1 y₁ hy₁.1 y₂ hy₂.1 hy₁.2 hy₂.2
      have hex : ∃ y ∈ W', y ∉ bad := exists_not_mem_of_not_countable hW'_cnt hbad_cnt
      have hαeq : α n = hex.choose := by
        rw [show α n = _ from WellFounded.fix_eq _ _ n]
        dsimp only
        rw [dite_eq_left hex]
      rw [hαeq]
      rcases hex.choose_spec with ⟨hyW', hybad⟩
      refine ⟨hyW', fun k hk => ?_, fun k hk hmem => ?_, fun k hk hmem => ?_⟩
      · by_contra hle
        push Not at hle
        exact hybad (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hle⟩)))
      · exact hybad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hmem⟩)))
      · exact hybad (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hyW', hmem⟩))
  have hα_mono : StrictMono α := fun a b hab => (hα_spec b).2.1 a hab
  have hα_not_r : ∀ m n : ℕ, α n ∉ r (α m) := by
    intro m n
    rcases lt_trichotomy m n with h | rfl | h
    · exact (hα_spec n).2.2.1 m h
    · exact hr_self (α m)
    · exact (hα_spec m).2.2.2 n h
  -- Step 3d: Define `V_row m ⊆ U (α m)` removing vertices with `α n ∈ F (α m, β)`.
  let V_row : ℕ → Set Ω := fun m =>
    {β ∈ U (α m) | ∀ n : ℕ, α n ∉ F (toLex (α m, β))}
  have hV_cnt : ∀ m : ℕ, ¬ (V_row m).Countable := by
    intro m
    let B : Set Ω := ⋃ n : ℕ, {β ∈ U (α m) | α n ∈ F (toLex (α m, β))}
    have hB_cnt : B.Countable := Set.countable_iUnion fun n => by
      apply Set.Subsingleton.countable
      intro β₁ hβ₁ β₂ hβ₂
      by_contra hne
      have hmem : α n ∈ F (toLex (α m, β₁)) ∩ F (toLex (α m, β₂)) :=
        Finset.mem_inter.mpr ⟨hβ₁.2, hβ₂.2⟩
      rw [hU_delta (α m) β₁ hβ₁.1 β₂ hβ₂.1 hne] at hmem
      exact hα_not_r m n hmem
    have hVeq : V_row m = U (α m) \ B := by
      ext β
      simp only [V_row, B, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists, not_and]
      tauto
    rw [hVeq]
    exact not_countable_diff_countable (hU_cnt (α m)) hB_cnt
  have hV_blue_cnt : ∀ (m n : ℕ) (β : Ω), β ∈ V_row m →
      ({γ ∈ V_row n | blue.Adj (toLex (α m, β)) (toLex (α n, γ))}).Countable := by
    intro m n β hβ
    have hnotF : α n ∉ F (toLex (α m, β)) := hβ.2 n
    rw [hF_mem] at hnotF
    push Not at hnotF
    refine hnotF.mono ?_
    intro γ hγ
    exact ⟨hU_sub (α n) hγ.1.1, hγ.2⟩
  -- Step 4: Simultaneous transfinite recursion on `ξ : Ω` (with inner `WellFounded.fix` on `ℕ`).
  have hV_ne : ∀ n : ℕ, Nonempty Ω := fun n => by
    rcases exists_not_mem_of_not_countable (hV_cnt n) Set.countable_empty with ⟨γ, _, _⟩
    exact ⟨γ⟩
  let step (prev : Set (ℕ × Ω)) : ℕ → Ω :=
    WellFounded.fix Nat.lt_wfRel.wf fun k inner =>
      let bad : Set Ω :=
        {γ : Ω | (k, γ) ∈ prev} ∪
        (⋃ p : prev, {γ ∈ V_row k | blue.Adj (toLex (α p.1.1, p.1.2)) (toLex (α k, γ))}) ∪
        (⋃ j : Fin k, {γ ∈ V_row k | blue.Adj (toLex (α j.1, inner j.1 j.2)) (toLex (α k, γ))})
      if h : ∃ γ ∈ V_row k, γ ∉ bad then h.choose else Classical.choice (hV_ne k)
  let x : Ω → ℕ → Ω := WellFounded.fix (wellFounded_lt (α := Ω)) fun ξ rec =>
    step {p : ℕ × Ω | ∃ η : {η : Ω // η < ξ}, rec η.1 η.2 p.1 = p.2}
  have hx_spec : ∀ ξ : Ω,
      (∀ n, x ξ n ∈ V_row n) ∧
      (∀ n, ∀ η < ξ, x ξ n ≠ x η n) ∧
      (∀ m n, ∀ η < ξ, ¬ blue.Adj (toLex (α m, x η m)) (toLex (α n, x ξ n))) ∧
      (∀ j n, j < n → ¬ blue.Adj (toLex (α j, x ξ j)) (toLex (α n, x ξ n))) := by
    intro ξ
    induction ξ using WellFounded.induction (wellFounded_lt (α := Ω)) with
    | h ξ ih =>
      let prev : Set (ℕ × Ω) := {p | ∃ η : {η : Ω // η < ξ}, x η.1 p.1 = p.2}
      have hdom_cnt : Countable {η : Ω // η < ξ} :=
        (countable_Iio_omega1 ξ).to_subtype
      have hprev_cnt : prev.Countable := by
        have hsub : prev ⊆ Set.range (fun q : {η : Ω // η < ξ} × ℕ => (q.2, x q.1.1 q.2)) := by
          rintro ⟨m, γ⟩ ⟨η, hη⟩
          dsimp only at hη
          subst hη
          exact ⟨(η, m), rfl⟩
        exact (Set.countable_range _).mono hsub
      have hprev_mem : ∀ p ∈ prev, p.2 ∈ V_row p.1 := by
        rintro ⟨m, γ⟩ ⟨⟨η, hη⟩, hγ⟩
        dsimp only at hγ
        subst hγ
        exact (ih η hη).1 m
      have hxeq : x ξ = step prev := by
        rw [show x ξ = _ from WellFounded.fix_eq _ _ ξ]
      have hinner : ∀ n : ℕ,
          step prev n ∈ V_row n ∧
          (∀ η < ξ, step prev n ≠ x η n) ∧
          (∀ m, ∀ η < ξ, ¬ blue.Adj (toLex (α m, x η m)) (toLex (α n, step prev n))) ∧
          (∀ j < n, ¬ blue.Adj (toLex (α j, step prev j)) (toLex (α n, step prev n))) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          let bad : Set Ω :=
            {γ : Ω | (n, γ) ∈ prev} ∪
            (⋃ p : prev, {γ ∈ V_row n | blue.Adj (toLex (α p.1.1, p.1.2)) (toLex (α n, γ))}) ∪
            (⋃ j : Fin n, {γ ∈ V_row n | blue.Adj (toLex (α j.1, step prev j.1)) (toLex (α n, γ))})
          have hbad_cnt : bad.Countable := by
            have : Countable prev := hprev_cnt.to_subtype
            have h0_cnt : ({γ : Ω | (n, γ) ∈ prev}).Countable := by
              have hsub : {γ : Ω | (n, γ) ∈ prev} ⊆ Prod.snd '' prev :=
                fun γ hγ => ⟨(n, γ), hγ, rfl⟩
              exact (hprev_cnt.image _).mono hsub
            exact (h0_cnt.union (Set.countable_iUnion fun (p : prev) =>
              hV_blue_cnt p.1.1 n p.1.2 (hprev_mem p.1 p.2))).union
              (Set.countable_iUnion fun j : Fin n =>
                hV_blue_cnt j.1 n (step prev j.1) (ihn j.1 j.2).1)
          have hex : ∃ γ ∈ V_row n, γ ∉ bad := exists_not_mem_of_not_countable (hV_cnt n) hbad_cnt
          have hstepeq : step prev n = hex.choose := by
            rw [show step prev n = _ from WellFounded.fix_eq _ _ n]
            dsimp only
            rw [dite_eq_left hex]
          rw [hstepeq]
          rcases hex.choose_spec with ⟨hγV, hγbad⟩
          refine ⟨hγV, fun η hη heq => ?_, fun m η hη hba => ?_, fun j hj hba => ?_⟩
          · exact hγbad (Or.inl (Or.inl ⟨⟨η, hη⟩, heq.symm⟩))
          · exact hγbad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(m, x η m), ⟨⟨η, hη⟩, rfl⟩⟩, hγV, hba⟩)))
          · exact hγbad (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hγV, hba⟩))
      rw [hxeq]
      exact ⟨fun n => (hinner n).1, fun n η hη => (hinner n).2.1 η hη,
        fun m n η hη => (hinner n).2.2.1 m η hη, fun j n hjn => (hinner n).2.2.2 j hjn⟩
  -- Build the final red clique `K` of order type `ω_1 * ω`.
  let K : ℕ → Set Ω := fun n => Set.range (fun ξ : Ω => x ξ n)
  have hK_cnt : ∀ n : ℕ, ¬ (K n).Countable := fun n => by
    apply not_countable_of_injective_omega1
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab.symm ((hx_spec b).2.1 n a h)
    · rfl
    · exact absurd hab ((hx_spec a).2.1 n b h)
  let S : Set V := {p : V | ∃ n : ℕ, (ofLex p).1 = α n ∧ (ofLex p).2 ∈ K n}
  have hS_cl : red.IsClique S := by
    rintro p ⟨n₁, hp1, ξ₁, hξ₁⟩ q ⟨n₂, hq1, ξ₂, hξ₂⟩ hpq
    dsimp only at hξ₁ hξ₂
    have hp_eq : p = toLex (α n₁, x ξ₁ n₁) := by
      rw [← hp1, hξ₁]; rfl
    have hq_eq : q = toLex (α n₂, x ξ₂ n₂) := by
      rw [← hq1, hξ₂]; rfl
    rw [hp_eq, hq_eq] at hpq ⊢
    apply hred_of_not_blue hpq
    rcases lt_trichotomy ξ₁ ξ₂ with hξ | rfl | hξ
    · exact (hx_spec ξ₂).2.2.1 n₁ n₂ ξ₁ hξ
    · rcases lt_trichotomy n₁ n₂ with hn | rfl | hn
      · exact (hx_spec ξ₁).2.2.2 n₁ n₂ hn
      · exact absurd rfl hpq
      · exact fun h => (hx_spec ξ₁).2.2.2 n₂ n₁ hn h.symm
    · exact fun h => (hx_spec ξ₁).2.2.1 n₂ n₁ ξ₂ hξ h.symm
  exact hno_red ⟨S, hS_cl, typeLT_union_rows hα_mono hK_cnt⟩

end Erdos597
