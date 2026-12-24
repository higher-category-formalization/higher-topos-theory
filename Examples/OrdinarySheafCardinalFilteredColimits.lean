module

public import HigherToposTheory.Chapter6.OrdinarySheafCardinalFilteredColimits

/-!
# Moving controls and cardinal-bound counterexample for `OrdinarySheafCardinalFilteredColimits`

Validates `HigherToposTheory.Chapter6.OrdinarySheafCardinalFilteredColimits` (Hub `#4089`):

1. **Finite site with non-monomorphic filtered sheaf diagram (`finiteDiscreteBoolTopology`,
   `tailMaxSheafDiagram`, `not_mono_tailMaxSheafDiagram_zero_to_one`,
   `isSheaf_colimit_tailMaxSheafDiagram`, `preservesColimitsOfShape_finiteDiscreteBool`)**:
   - On the finite site `Finset Bool` (`FinCategory (Finset Bool)`) equipped with the discrete
     two-point covering topology, constructs an `ℕ`-indexed filtered sequence of sheaves whose
     sections at `n` take values in `{ x : ℕ // n ≤ x }` with transitions `x ↦ max x m`.
   - Every transition `n ⟶ n + 1` fails to be monomorphic (`0` and `1` merge at `n = 1`), yet by
     `isSheaf_of_isColimit_of_finCategory`, `preservesColimitsOfShape_sheafToPresheaf_of_finCategory`,
     and `preservesColimitsOfShape_sheafification_of_finCategory`, the pointwise presheaf colimit is
     a sheaf and both `sheafToPresheaf` and `sheafification` preserve `ℕ`-indexed colimits.
2. **Infinite discrete site `Set ℕ` — failure of `ℵ₀`-filtered presheaf colimit and recovery at a
   regular cardinal `κ > |Arrow (Set ℕ)|` (`discreteNatTopology`, `boundedSupportSheafDiagram`,
   `not_isSheaf_colimit_boundedSupportSheafDiagram`,
   `not_preservesColimitsOfShape_nat_discreteNatTopology`,
   `not_hasCardinalLT_arrow_set_nat_aleph0`, `not_isCardinalFiltered_nat_succ_aleph0`,
   `accessible_discreteNatTopology`)**:
   - On `(Set ℕ, discreteNatTopology)`, the `ℕ`-indexed directed sequence of sheaves supported on
     `{0, ..., m - 1}` (`PLift (∀ k ∈ U, k < m)`) has empty pointwise presheaf colimit on
     `Set.univ`, whereas the singleton-open covering sieve carries an inhabited compatible matching
     family; hence the pointwise presheaf colimit is **not** a sheaf and
     `sheafToPresheaf discreteNatTopology (Type 0)` does **not** preserve `ℕ`-indexed colimits.
   - Witnesses that `Arrow (Set ℕ)` violates `HasCardinalLT _ ℵ₀` and `ℕ` violates
     `IsCardinalFiltered ℕ (Order.succ ℵ₀)`, while `exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf`,
     `isAccessible_sheafToPresheaf_small`, and `isAccessible_sheafification_small` supply an
     infinite regular cardinal `κ` at which both `sheafToPresheaf` and `sheafification` are
     `κ`-accessible.
-/

public section

open CategoryTheory ConcreteCategory Limits Opposite
open HigherToposTheory.OrdinarySheafCardinalFilteredColimits

namespace OrdinarySheafCardinalFilteredColimitsExample

noncomputable section

/-! ### 1. Finite site `Finset Bool` with non-monomorphic `ℕ`-filtered sheaf transitions -/

/-- The discrete covering Grothendieck topology on the finite poset `Finset Bool`: a sieve `S` on
`U : Finset Bool` covers `U` iff `S` contains `{b} ↪ U` for every point `b ∈ U`. -/
def finiteDiscreteBoolTopology : GrothendieckTopology (Finset Bool) where
  sieves U := { S | ∀ (b : Bool) (hb : b ∈ U), S (homOfLE (Finset.singleton_subset_iff.2 hb)) }
  top_mem' _ _ _ := trivial
  pullback_stable' {U V} S f hS b hbV := by
    have hbU : b ∈ U := leOfHom f hbV
    change S (homOfLE (Finset.singleton_subset_iff.2 hbV) ≫ f)
    rw [Subsingleton.elim (homOfLE (Finset.singleton_subset_iff.2 hbV) ≫ f)
      (homOfLE (Finset.singleton_subset_iff.2 hbU))]
    exact hS b hbU
  transitive' {U} S hS R hR b hbU := by
    have hSing : S (homOfLE (Finset.singleton_subset_iff.2 hbU)) := hS b hbU
    have hPull : R (homOfLE (Finset.singleton_subset_iff.2 (Finset.mem_singleton_self b)) ≫
        homOfLE (Finset.singleton_subset_iff.2 hbU)) :=
      hR hSing b (Finset.mem_singleton_self b)
    rw [Subsingleton.elim
      (homOfLE (Finset.singleton_subset_iff.2 (Finset.mem_singleton_self b)) ≫
        homOfLE (Finset.singleton_subset_iff.2 hbU))
      (homOfLE (Finset.singleton_subset_iff.2 hbU))] at hPull
    exact hPull

/-- Presheaf at stage `n : ℕ` on `Finset Bool` assigning to `U` functions from `{ b // b ∈ U }`
into `{ x : ℕ // n ≤ x }`. -/
def tailMaxPresheaf (n : ℕ) : (Finset Bool)ᵒᵖ ⥤ Type 0 where
  obj U := ({ b : Bool // b ∈ U.unop }) → { x : ℕ // n ≤ x }
  map f := ↾fun s b ↦ s ⟨b.1, leOfHom f.unop b.2⟩

/-- Every `tailMaxPresheaf n` is a `finiteDiscreteBoolTopology`-sheaf. -/
theorem isSheaf_tailMaxPresheaf (n : ℕ) :
    Presheaf.IsSheaf finiteDiscreteBoolTopology (tailMaxPresheaf n) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨?_, ?_⟩
  · intro x t₁ t₂ ht₁ ht₂
    funext ⟨b, hbU⟩
    have hf : S (homOfLE (Finset.singleton_subset_iff.2 hbU)) := hS b hbU
    have h₁ := congrFun (ht₁ (homOfLE (Finset.singleton_subset_iff.2 hbU)) hf)
      ⟨b, Finset.mem_singleton_self b⟩
    have h₂ := congrFun (ht₂ (homOfLE (Finset.singleton_subset_iff.2 hbU)) hf)
      ⟨b, Finset.mem_singleton_self b⟩
    exact h₁.trans h₂.symm
  · intro x hx
    refine ⟨fun ⟨b, hbU⟩ ↦
      x (homOfLE (Finset.singleton_subset_iff.2 hbU)) (hS b hbU)
        ⟨b, Finset.mem_singleton_self b⟩, ?_⟩
    intro V f hfV
    funext ⟨b, hbV⟩
    have hbU : b ∈ U := leOfHom f hbV
    have hcomm : homOfLE (Finset.singleton_subset_iff.2 hbV) ≫ f =
        homOfLE (Finset.singleton_subset_iff.2 hbU) ≫ 𝟙 U :=
      Subsingleton.elim _ _
    have hCompat := hx (homOfLE (Finset.singleton_subset_iff.2 hbV)) (𝟙 _)
      hfV (hS b hbU) hcomm
    exact (congrFun hCompat ⟨b, Finset.mem_singleton_self b⟩).symm

/-- Non-monomorphic `ℕ`-indexed filtered diagram of sheaves on `(Finset Bool, finiteDiscreteBoolTopology)`
whose transition `m ≤ n` applies `x ↦ max x n`. -/
def tailMaxSheafDiagram : ℕ ⥤ Sheaf finiteDiscreteBoolTopology (Type 0) where
  obj n := ⟨tailMaxPresheaf n, isSheaf_tailMaxPresheaf n⟩
  map {m n} h := ⟨{
    app := fun U ↦ ↾fun s b ↦ ⟨max (s b).1 n, le_max_right _ _⟩
    naturality := fun _ _ _ ↦ rfl }⟩
  map_id n := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    funext b
    exact Subtype.ext (Nat.max_eq_left (s b).2)
  map_comp {a b c} hab hbc := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    funext pt
    apply Subtype.ext
    change max (s pt).1 c = max (max (s pt).1 b) c
    rw [Nat.max_assoc, Nat.max_eq_right (leOfHom hbc)]

/-- The transition `0 ⟶ 1` of `tailMaxSheafDiagram` is **not** a monomorphism (`0` and `1` both
collapse to `max · 1 = 1`). -/
theorem not_mono_tailMaxSheafDiagram_zero_to_one :
    ¬ Mono (tailMaxSheafDiagram.map (homOfLE (Nat.zero_le 1))) := by
  intro hMono
  have : Mono (tailMaxSheafDiagram.map (homOfLE (Nat.zero_le 1))) := hMono
  let g₀ : tailMaxSheafDiagram.obj 0 ⟶ tailMaxSheafDiagram.obj 0 :=
    ⟨{ app := fun _ ↦ ↾fun _ _ ↦ ⟨0, Nat.zero_le 0⟩, naturality := fun _ _ _ ↦ rfl }⟩
  let g₁ : tailMaxSheafDiagram.obj 0 ⟶ tailMaxSheafDiagram.obj 0 :=
    ⟨{ app := fun _ ↦ ↾fun _ _ ↦ ⟨1, Nat.zero_le 1⟩, naturality := fun _ _ _ ↦ rfl }⟩
  have hEq : g₀ ≫ tailMaxSheafDiagram.map (homOfLE (Nat.zero_le 1)) =
      g₁ ≫ tailMaxSheafDiagram.map (homOfLE (Nat.zero_le 1)) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext _
    apply ConcreteCategory.hom_ext
    intro _
    funext _
    exact Subtype.ext rfl
  have hgEq : g₀ = g₁ := (cancel_mono _).1 hEq
  let s₀ : (tailMaxPresheaf 0).obj (op Finset.univ) := fun _ ↦ ⟨0, Nat.zero_le 0⟩
  have hApp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m ↦ m.hom) hgEq) (op Finset.univ)) s₀
  have hVal := congrFun hApp ⟨false, Finset.mem_univ false⟩
  exact Nat.zero_ne_one (congrArg Subtype.val hVal)

/-- **Control 1a (`isSheaf_colimit_tailMaxSheafDiagram`)**:
Despite non-monomorphic transitions, the pointwise presheaf colimit of `tailMaxSheafDiagram` on the
finite site `(Finset Bool, finiteDiscreteBoolTopology)` is a sheaf. -/
theorem isSheaf_colimit_tailMaxSheafDiagram :
    Presheaf.IsSheaf finiteDiscreteBoolTopology
      (colimit (tailMaxSheafDiagram ⋙ sheafToPresheaf finiteDiscreteBoolTopology (Type 0))) := by
  let : Fintype (Finset Bool) := inferInstance
  let : FinCategory (Finset Bool) :=
    { fintypeHom := fun U V ↦ @Fintype.ofFinite (U ⟶ V) Finite.of_subsingleton }
  exact isSheaf_of_isColimit_of_finCategory tailMaxSheafDiagram
    (colimit.cocone _) (colimit.isColimit _)

/-- **Control 1b (`preservesColimitsOfShape_finiteDiscreteBool`)**:
Both `sheafToPresheaf` and `sheafification` on `(Finset Bool, finiteDiscreteBoolTopology)` preserve
all `ℕ`-indexed filtered colimits. -/
theorem preservesColimitsOfShape_finiteDiscreteBool :
    letI : Small.{0} (Arrow (Finset Bool)) := inferInstance
    letI : HasSheafify finiteDiscreteBoolTopology (Type 0) :=
      hasSheafify_type_of_small_arrow.{0} finiteDiscreteBoolTopology
    PreservesColimitsOfShape ℕ (sheafToPresheaf finiteDiscreteBoolTopology (Type 0)) ∧
      PreservesColimitsOfShape ℕ (sheafification finiteDiscreteBoolTopology (Type 0)) := by
  let : Small.{0} (Arrow (Finset Bool)) := inferInstance
  let : HasSheafify finiteDiscreteBoolTopology (Type 0) :=
    hasSheafify_type_of_small_arrow.{0} finiteDiscreteBoolTopology
  let : Fintype (Finset Bool) := inferInstance
  let : FinCategory (Finset Bool) :=
    { fintypeHom := fun U V ↦ @Fintype.ofFinite (U ⟶ V) Finite.of_subsingleton }
  exact ⟨preservesColimitsOfShape_sheafToPresheaf_of_finCategory finiteDiscreteBoolTopology ℕ,
    preservesColimitsOfShape_sheafification_of_finCategory finiteDiscreteBoolTopology ℕ⟩

/-! ### 2. Infinite discrete site `Set ℕ` — failure at `ℵ₀` and recovery at regular `κ` -/

/-- The discrete covering Grothendieck topology on `Set ℕ`: a sieve `S` on `U : Set ℕ` covers `U`
iff `S` contains `{n} ↪ U` for every `n ∈ U`. -/
def discreteNatTopology : GrothendieckTopology (Set ℕ) where
  sieves U := { S | ∀ (n : ℕ) (hn : n ∈ U), S (homOfLE (Set.singleton_subset_iff.2 hn)) }
  top_mem' _ _ _ := trivial
  pullback_stable' {U V} S f hS n hnV := by
    have hnU : n ∈ U := leOfHom f hnV
    change S (homOfLE (Set.singleton_subset_iff.2 hnV) ≫ f)
    rw [Subsingleton.elim (homOfLE (Set.singleton_subset_iff.2 hnV) ≫ f)
      (homOfLE (Set.singleton_subset_iff.2 hnU))]
    exact hS n hnU
  transitive' {U} S hS R hR n hnU := by
    have hSing : S (homOfLE (Set.singleton_subset_iff.2 hnU)) := hS n hnU
    have hPull : R (homOfLE (Set.singleton_subset_iff.2 (Set.mem_singleton n)) ≫
        homOfLE (Set.singleton_subset_iff.2 hnU)) :=
      hR hSing n (Set.mem_singleton n)
    rw [Subsingleton.elim
      (homOfLE (Set.singleton_subset_iff.2 (Set.mem_singleton n)) ≫
        homOfLE (Set.singleton_subset_iff.2 hnU))
      (homOfLE (Set.singleton_subset_iff.2 hnU))] at hPull
    exact hPull

/-- Stage-`m` presheaf on `Set ℕ` supported on `{0, ..., m - 1}`: singleton when `U ⊆ {0, ..., m - 1}`
and empty when `U` contains an element `≥ m`. -/
def boundedSupportPresheaf (m : ℕ) : (Set ℕ)ᵒᵖ ⥤ Type 0 where
  obj U := PLift (∀ k ∈ U.unop, k < m)
  map f := ↾fun h ↦ ⟨fun k hk ↦ h.down k (leOfHom f.unop hk)⟩

/-- Every `boundedSupportPresheaf m` is a `discreteNatTopology`-sheaf. -/
theorem isSheaf_boundedSupportPresheaf (m : ℕ) :
    Presheaf.IsSheaf discreteNatTopology (boundedSupportPresheaf m) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨fun _ a b _ _ ↦ by cases a; cases b; rfl, ?_⟩
  intro x _
  refine ⟨⟨fun k hkU ↦
    (x (homOfLE (Set.singleton_subset_iff.2 hkU)) (hS k hkU)).down k (Set.mem_singleton k)⟩, ?_⟩
  intro V f hf
  cases x f hf
  rfl

/-- The `ℕ`-indexed directed diagram of sheaves `boundedSupportPresheaf m` on `(Set ℕ, discreteNatTopology)`. -/
def boundedSupportSheafDiagram : ℕ ⥤ Sheaf discreteNatTopology (Type 0) where
  obj m := ⟨boundedSupportPresheaf m, isSheaf_boundedSupportPresheaf m⟩
  map h := ⟨{
    app := fun _ ↦ ↾fun s ↦ ⟨fun k hk ↦ lt_of_lt_of_le (s.down k hk) (leOfHom h)⟩
    naturality := fun _ _ _ ↦ rfl }⟩

/-- The sieve on `Set.univ : Set ℕ` consisting of subsets contained in at most one singleton `{n}`. -/
def singletonSubsetsSieve : Sieve (Set.univ : Set ℕ) where
  arrows V _ := ∃ n : ℕ, V ⊆ ({n} : Set ℕ)
  downward_closed := fun ⟨n, hn⟩ f ↦ ⟨n, Set.Subset.trans (leOfHom f) hn⟩

theorem singletonSubsetsSieve_mem :
    singletonSubsetsSieve ∈ discreteNatTopology (Set.univ : Set ℕ) :=
  fun n _ ↦ ⟨n, Set.Subset.rfl⟩

/-- **Control 2a (`not_isSheaf_colimit_boundedSupportSheafDiagram`)**:
The pointwise presheaf colimit `P` of `boundedSupportSheafDiagram` on `(Set ℕ, discreteNatTopology)`
is empty on `Set.univ`, yet `singletonSubsetsSieve` carries a compatible matching family for `P`;
therefore `P` is **not** a `discreteNatTopology`-sheaf. -/
theorem not_isSheaf_colimit_boundedSupportSheafDiagram :
    let P := colimit (boundedSupportSheafDiagram ⋙ sheafToPresheaf discreteNatTopology (Type 0))
    IsEmpty (P.obj (op (Set.univ : Set ℕ))) ∧
      (∃ x : Presieve.FamilyOfElements P singletonSubsetsSieve.arrows, x.Compatible) ∧
      ¬ Presheaf.IsSheaf discreteNatTopology P := by
  let G := boundedSupportSheafDiagram ⋙ sheafToPresheaf discreteNatTopology (Type 0)
  let P := colimit G
  have hEmptyUniv : IsEmpty (P.obj (op (Set.univ : Set ℕ))) := by
    refine ⟨fun s ↦ ?_⟩
    have hColim : IsColimit (((evaluation (Set ℕ)ᵒᵖ (Type 0)).obj
        (op (Set.univ : Set ℕ))).mapCocone (colimit.cocone G)) :=
      isColimitOfPreserves _ (colimit.isColimit G)
    obtain ⟨m, sm, -⟩ := Types.jointly_surjective_of_isColimit hColim s
    exact Nat.lt_irrefl m (sm.down m trivial)
  have hSubSing : ∀ (W : Set ℕ) (n : ℕ), W ⊆ ({n} : Set ℕ) →
      Subsingleton (P.obj (op W)) := by
    intro W _ _
    refine ⟨fun a b ↦ ?_⟩
    have hColimW : IsColimit (((evaluation (Set ℕ)ᵒᵖ (Type 0)).obj (op W)).mapCocone
        (colimit.cocone G)) :=
      isColimitOfPreserves _ (colimit.isColimit G)
    obtain ⟨m₁, a₁, ha₁⟩ := Types.jointly_surjective_of_isColimit hColimW a
    obtain ⟨m₂, b₂, hb₂⟩ := Types.jointly_surjective_of_isColimit hColimW b
    let m : ℕ := max m₁ m₂
    have h₁ : (colimit.ι G m).app (op W)
        ((G.map (homOfLE (le_max_left m₁ m₂))).app (op W) a₁) = a := by
      exact (congr_hom (NatTrans.congr_app (colimit.w G (homOfLE (le_max_left m₁ m₂))) (op W))
        a₁).trans ha₁
    have h₂ : (colimit.ι G m).app (op W)
        ((G.map (homOfLE (le_max_right m₁ m₂))).app (op W) b₂) = b := by
      exact (congr_hom (NatTrans.congr_app (colimit.w G (homOfLE (le_max_right m₁ m₂))) (op W))
        b₂).trans hb₂
    rw [← h₁, ← h₂]
    exact congrArg ((colimit.ι G m).app (op W)) (by
      cases (G.map (homOfLE (le_max_left m₁ m₂))).app (op W) a₁
      cases (G.map (homOfLE (le_max_right m₁ m₂))).app (op W) b₂
      rfl)
  let fam : Presieve.FamilyOfElements P singletonSubsetsSieve.arrows :=
    fun V _ hV ↦
      (colimit.ι G (Classical.choose hV + 1)).app (op V)
        ⟨fun k hkV ↦ by
          have hkEq : k = Classical.choose hV :=
            Set.mem_singleton_iff.1 ((Classical.choose_spec hV) hkV)
          omega⟩
  have hCompat : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ _
    obtain ⟨n, hn⟩ := hf₁
    have : Subsingleton (P.obj (op Z)) :=
      hSubSing Z n (Set.Subset.trans (leOfHom g₁) hn)
    exact Subsingleton.elim _ _
  refine ⟨hEmptyUniv, ⟨fam, hCompat⟩, fun hSheaf ↦ ?_⟩
  have hFor := hSheaf.isSheafFor singletonSubsetsSieve singletonSubsetsSieve_mem
  exact hEmptyUniv.false (hFor.amalgamate fam hCompat)

/-- **Control 2b (`not_preservesColimitsOfShape_nat_discreteNatTopology`)**:
`sheafToPresheaf discreteNatTopology (Type 0)` does **not** preserve `ℕ`-indexed colimits. -/
theorem not_preservesColimitsOfShape_nat_discreteNatTopology :
    ¬ PreservesColimitsOfShape ℕ (sheafToPresheaf discreteNatTopology (Type 0)) := by
  intro hPres
  let : Small.{0} (Arrow (Set ℕ)) := inferInstance
  let : HasSheafify discreteNatTopology (Type 0) :=
    hasSheafify_type_of_small_arrow.{0} discreteNatTopology
  have : PreservesColimitsOfShape ℕ (sheafToPresheaf discreteNatTopology (Type 0)) := hPres
  let S : Sheaf discreteNatTopology (Type 0) := colimit boundedSupportSheafDiagram
  let e : (sheafToPresheaf discreteNatTopology (Type 0)).obj S ≅
      colimit (boundedSupportSheafDiagram ⋙ sheafToPresheaf discreteNatTopology (Type 0)) :=
    preservesColimitIso (sheafToPresheaf discreteNatTopology (Type 0)) boundedSupportSheafDiagram
  have hSheafColim : Presheaf.IsSheaf discreteNatTopology
      (colimit (boundedSupportSheafDiagram ⋙ sheafToPresheaf discreteNatTopology (Type 0))) :=
    (Presheaf.isSheaf_of_iso_iff e).1 S.2
  exact not_isSheaf_colimit_boundedSupportSheafDiagram.2.2 hSheafColim

/-- `Arrow (Set ℕ)` is infinite (`¬ HasCardinalLT (Arrow (Set ℕ)) ℵ₀`), explaining why `κ = ℵ₀`
does not apply to `(Set ℕ, discreteNatTopology)`. -/
theorem not_hasCardinalLT_arrow_set_nat_aleph0 :
    ¬ HasCardinalLT (Arrow (Set ℕ)) Cardinal.aleph0.{0} := by
  intro hFin
  have hOb : Finite (Set ℕ) :=
    (hasCardinalLT_aleph0_iff (Set ℕ)).1 (hasCardinalLT_ob_of_arrow hFin)
  have hNatFin : Finite ℕ :=
    Finite.of_injective (fun n : ℕ ↦ ({n} : Set ℕ)) fun _ _ h ↦
      Set.singleton_eq_singleton_iff.1 h
  exact not_finite ℕ

/-- `ℕ` is `ℵ₀`-filtered (`IsFiltered ℕ`) but **not** `(ℵ₀)⁺`-filtered. -/
theorem not_isCardinalFiltered_nat_succ_aleph0 :
    ¬ @IsCardinalFiltered ℕ _ (Order.succ Cardinal.aleph0.{0})
      ⟨Cardinal.isRegular_succ le_rfl⟩ := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  let : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
  intro hFilt
  have : IsCardinalFiltered ℕ κ := hFilt
  have hNatLT : HasCardinalLT ℕ κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
    exact Order.lt_succ Cardinal.aleph0.{0}
  obtain ⟨M, ⟨hBound⟩⟩ := IsCardinalFiltered.exists_max (κ := κ) (id : ℕ → ℕ) hNatLT
  exact Nat.not_succ_le_self M (leOfHom (hBound (M + 1)))

/-- **Control 2c (`accessible_discreteNatTopology`)**:
Even on the infinite site `(Set ℕ, discreteNatTopology)`, choosing a regular cardinal
`κ > |Arrow (Set ℕ)|` makes both `sheafToPresheaf` and `sheafification` `κ`-accessible (hence
`Functor.IsAccessible.{0}`). -/
theorem accessible_discreteNatTopology :
    letI : Small.{0} (Arrow (Set ℕ)) := inferInstance
    letI : HasSheafify discreteNatTopology (Type 0) :=
      hasSheafify_type_of_small_arrow.{0} discreteNatTopology
    Functor.IsAccessible.{0} (sheafToPresheaf discreteNatTopology (Type 0)) ∧
      Functor.IsAccessible.{0} (sheafification discreteNatTopology (Type 0)) ∧
      ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
        HasCardinalLT (Set ℕ) κ ∧
        HasCardinalLT (Arrow (Set ℕ)) κ ∧
        (sheafToPresheaf discreteNatTopology (Type 0)).IsCardinalAccessible κ := by
  let : Small.{0} (Arrow (Set ℕ)) := inferInstance
  obtain ⟨κ, hFact, hOb, -, hArr, hAcc⟩ :=
    exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf.{0} discreteNatTopology
  exact ⟨isAccessible_sheafToPresheaf_small discreteNatTopology,
    isAccessible_sheafification_small discreteNatTopology,
    ⟨κ, hFact, hOb, hArr, hAcc⟩⟩

end

end OrdinarySheafCardinalFilteredColimitsExample
