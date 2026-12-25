module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.IndFreeCocompletion
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams

/-!
# Simpson's characterizations of presentable ∞-categories

[HTT Theorem 5.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475) (April 9, 2017,
printed pp. 457–460).

For a quasicategory `C : SSet.{u + 1}` (where small means `u`-small, matching HTT Definitions
5.4.2.1 and 5.5.0.1 in `HigherToposTheory.Chapter6.LiteralAccessibility`), the following six
conditions are equivalent:

1. `C` is presentable: `IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C` (equivalently
   `IsPresentableQuasicategory.{u, u + 1} C`).
2. `C` is accessible, and for every regular cardinal `κ`, the full subcategory `C^κ` of `κ`-compact
   objects admits `κ`-small colimits (`HasColimitsInAllCompactSubcategories`).
3. There exists a regular cardinal `κ` such that `C` is `κ`-accessible and `C^κ` admits `κ`-small
   colimits (`HasColimitsInAccessibleCompactSubcategory`).
4. There exists a regular cardinal `κ`, a small ∞-category `D` admitting `κ`-small colimits, and a
   categorical equivalence `Ind_κ(D) ⟶ C` (`HasKappaClosedIndPresentation`).
5. There exists a small ∞-category `D` such that `C` is an accessible localization of `P(D)`
   (`IsAccessiblePresheafLocalization`).
6. `C` is locally small and admits small colimits, and there exist a regular cardinal `κ` and a
   small set `S` of `κ`-compact objects of `C` such that every object of `C` is a colimit of a
   small diagram taking values in the full subcategory of `C` spanned by `S`
   (`HasCompactColimitGenerators`).

## Main statements

* `simpsonPresentability_tfae`: **HTT Theorem 5.5.1.1**, six-way `List.TFAE` with clause (1) in the
  literal Definition 5.5.0.1 / Definition 5.4.2.1 form.
* `isPresentableQuasicategory_tfae`: the same six-way `List.TFAE` with clause (1) expressed as
  `IsPresentableQuasicategory.{u, u + 1} C`.
* `isAccessiblePresheafLocalization_tfae`: by HTT Proposition 5.5.1.2, for a localization adjunction
  `L : P(D) ⟶ C ⊣ R : C ⟶ P(D)`, accessibility of the localization functor `L ≫ R`, accessibility
  of `C`, and accessibility of the right adjoint `R` are equivalent.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories
  (IsKappaSmall categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    fullyFaithfulSSetULift isKappaSmall_ulift_iff quasicategory_ulift_iff uliftJoinStdIso)
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory.SimpsonTheorem

noncomputable section

/-! ### The six printed conditions -/

/-- Clause (2) of HTT Theorem 5.5.1.1: `C` is accessible, and for every small regular cardinal `κ`
the full subcategory `C^κ` of `κ`-compact objects admits `κ`-small colimits. -/
@[expose] def HasColimitsInAllCompactSubcategories (C : SSet.{u + 1}) : Prop :=
  IsIndAccessible.{u} C ∧
    ∀ κ : Cardinal.{u}, κ.IsRegular →
      IsKappaClosed (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) κ

/-- Clause (3) of HTT Theorem 5.5.1.1: there exists a small regular cardinal `κ` such that `C` is
`κ`-accessible and the full subcategory `C^κ` admits `κ`-small colimits. -/
@[expose] def HasColimitsInAccessibleCompactSubcategory (C : SSet.{u + 1}) : Prop :=
  ∃ κ : Cardinal.{u}, IsIndKappaAccessible.{u} C κ ∧
    IsKappaClosed (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) κ

/-- Clause (4) of HTT Theorem 5.5.1.1: there exist a small regular cardinal `κ`, a small
∞-category `D` admitting `κ`-small colimits, and a categorical equivalence `Ind_κ(D) ⟶ C`. -/
@[expose] def HasKappaClosedIndPresentation (C : SSet.{u + 1}) : Prop :=
  ∃ (κ : Cardinal.{u}) (D : SSet.{u}) (_ : D.Quasicategory),
    IsKappaClosed D κ ∧
    ∃ e : (indObjects D κ : SSet.{u + 1}) ⟶ C, categoricalEquivalences e

/-- Clause (5) of HTT Theorem 5.5.1.1: there exists a small ∞-category `D` such that `C` is an
accessible localization of `P(D)`. -/
@[expose] def IsAccessiblePresheafLocalization (C : SSet.{u + 1}) : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory)
    (L : printedPresheaves D ⟶ C) (R : C ⟶ printedPresheaves D),
    IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧
    ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ

/-- Clause (6) of HTT Theorem 5.5.1.1: `C` is locally small and admits small colimits, and there
exist a small regular cardinal `κ` and a small set `S` of `κ`-compact objects of `C` such that every
object of `C` is a colimit of a small diagram taking values in the full subcategory of `C` spanned
by `S`. -/
@[expose] def HasCompactColimitGenerators (C : SSet.{u + 1}) : Prop :=
  IsLocallySmallQuasicategory.{u, u + 1} C ∧
    AdmitsSmallColimits.{u, u + 1} C ∧
    ∃ (κ : Cardinal.{u}) (_ : κ.IsRegular) (S : Set (C _⦋0⦌)) (_ : Small.{u} S),
      (∀ x ∈ S, IsKappaCompactObject.{u + 1, u, u} κ x) ∧
      ∀ x : C _⦋0⦌,
        ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
          (d : K ⟶ (fullSubcategory C (fun z ↦ HomotopyCategory.objEquiv z ∈ S) : SSet.{u + 1}))
          (c : simplicialRightCone K ⟶ C),
          simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory C _).ι ∧
          IsColimitDiagram c ∧
          Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x)

/-! ### Helper lemmas -/

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaClosed_of_ulift {D : SSet.{u}} {κ : Cardinal.{u}}
    (hD : IsKappaClosed ((SSet.uliftFunctor.{u + 1, u}).obj D) κ) :
    IsKappaClosed D κ := by
  have hDq : D.Quasicategory := (quasicategory_ulift_iff D).1 hD.quasicategory
  refine ⟨hDq, hD.isRegular, fun {J} hJ p ↦ ?_⟩
  let U := SSet.uliftFunctor.{u + 1, u}
  have hUJ : HasCardinalLT (U.obj J).N κ := (isKappaSmall_ulift_iff J κ).2 hJ
  obtain ⟨c, hbase, hcol⟩ := hD.exists_colimitDiagram hUJ (U.map p)
  let q : LeanFormalizations.Quasicategories.simplicialJoin J (Δ[0] : SSet.{u}) ⟶ D :=
    fullyFaithfulSSetULift.{u, u + 1}.preimage
      ((uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ c)
  have hUq : U.map q = (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ c :=
    fullyFaithfulSSetULift.{u, u + 1}.map_preimage _
  have hqCone : IndAmbient.liftCone.{u, u + 1} q = c := by
    change (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫ U.map q = c
    rw [hUq, Iso.inv_hom_id_assoc]
  have hqBase : simplicialRightConeDiagram.app J ≫ q = p := by
    apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
    have hdiag : simplicialRightConeDiagram.app (U.obj J) ≫ c =
        U.map (simplicialRightConeDiagram.app J ≫ q) := by
      rw [← hqCone]
      exact IndAmbient.liftCone_diagram.{u, u + 1} q
    exact hdiag.symm.trans hbase
  have hqCol : IsColimitDiagram q :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q).1 (hqCone.symm ▸ hcol)
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hqBase⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 (by rwa [Equiv.apply_symm_apply])⟩

private theorem isFullyFaithful_of_categoricalEquivalences_local {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1

private theorem exists_homotopyInverse_local {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} (hf : categoricalEquivalences f) :
    ∃ g : B ⟶ A, categoricalEquivalences g ∧ AreHomotopic (f ≫ g) (𝟙 A) ∧
      AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hfg' : AreHomotopic (f ≫ g) (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg
  have hgf' : AreHomotopic (g ≫ f) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  exact ⟨g, hg, hfg', hgf'⟩

private theorem colimitConeApex_eq_vertex {K C : SSet.{u + 1}} (c : simplicialRightCone K ⟶ C) :
    colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
  unfold colimitConeApex simplicialRightConeVertex
  exact SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) c

/-- A small type indexing all `κ`-small diagrams in a small simplicial set `A : SSet.{u}` up to
isomorphism. -/
private structure SmallShapeDiagram (A : SSet.{u}) (κ : Cardinal.{u}) : Type u where
  obj : SimplexCategoryᵒᵖ → Set κ.out
  map : ∀ {m n : SimplexCategoryᵒᵖ}, (m ⟶ n) → obj m → obj n
  map_id : ∀ (m : SimplexCategoryᵒᵖ) (x : obj m), map (𝟙 m) x = x
  map_comp : ∀ {m n p : SimplexCategoryᵒᵖ} (f : m ⟶ n) (g : n ⟶ p) (x : obj m),
    map (f ≫ g) x = map g (map f x)
  diag : ∀ (m : SimplexCategoryᵒᵖ), obj m → A.obj m
  diag_nat : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : obj m),
    diag n (map f x) = A.map f (diag m x)

private def SmallShapeDiagram.toSSet {A : SSet.{u}} {κ : Cardinal.{u}}
    (α : SmallShapeDiagram A κ) : SSet.{u} where
  obj m := α.obj m
  map f := TypeCat.ofHom (α.map f)
  map_id m := ConcreteCategory.hom_ext _ _ (α.map_id m)
  map_comp f g := ConcreteCategory.hom_ext _ _ (α.map_comp f g)

private def SmallShapeDiagram.toMap {A : SSet.{u}} {κ : Cardinal.{u}}
    (α : SmallShapeDiagram A κ) : α.toSSet ⟶ A where
  app m := TypeCat.ofHom (α.diag m)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (α.diag_nat f)

private abbrev SmallKappaDiagram (A : SSet.{u}) (κ : Cardinal.{u}) : Type u :=
  { α : SmallShapeDiagram A κ // HasCardinalLT α.toSSet.N κ }

private theorem hasCardinalLT_simplices_of_N {K : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT (K.obj m) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rcases m with ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ n =>
    refine (hasCardinalLT_sigma (fun s : K.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hK
      (fun _ ↦ hasCardinalLT_of_finite _ κ hκ.aleph0_le)).of_surjective
        (fun ⟨s, f⟩ ↦ K.map f.op s.simplex) ?_
    intro x
    obtain ⟨m', f, _, y, hy⟩ := K.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem small_of_hasCardinalLT_N {K : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) : FunctorToTypes.Small.{u} K := by
  intro m
  have h := hasCardinalLT_simplices_of_N hκ hK m
  rw [HasCardinalLT] at h
  have hle : #(ULift.{u} (K.obj m)) ≤ #(ULift.{u + 1} κ.out) := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_out] using h.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
  exact small_of_injective (f := fun x : K.obj m ↦ (e (ULift.up x)).down)
    (fun x y hxy ↦ ULift.up.inj (e.injective (ULift.down_injective hxy)))

private theorem exists_smallKappaDiagram_iso {A : SSet.{u}} {K : SSet.{u + 1}}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ)
    (g : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A) :
    ∃ (α : SmallKappaDiagram A κ)
      (e : K ≅ (SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet),
      e.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map α.1.toMap = g := by
  have hEmb (m : SimplexCategoryᵒᵖ) : Nonempty (K.obj m ↪ κ.out) := by
    have h := hasCardinalLT_simplices_of_N hκ hK m
    rw [HasCardinalLT] at h
    have hle : #(ULift.{u} (K.obj m)) ≤ #(ULift.{u + 1} κ.out) := by
      simpa [Cardinal.mk_uLift, Cardinal.mk_out] using h.le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
    exact ⟨⟨fun x ↦ (f (ULift.up x)).down,
      fun x y hxy ↦ ULift.up.inj (f.injective (ULift.down_injective hxy))⟩⟩
  let emb (m : SimplexCategoryᵒᵖ) : K.obj m ↪ κ.out := Classical.choice (hEmb m)
  let eqv (m : SimplexCategoryᵒᵖ) : K.obj m ≃ Set.range (emb m) :=
    Equiv.ofInjective (emb m) (emb m).injective
  let α : SmallShapeDiagram A κ :=
    { obj := fun m ↦ Set.range (emb m)
      map := fun {m n} f x ↦ eqv n (K.map f ((eqv m).symm x))
      map_id := fun m x ↦ by simp
      map_comp := fun f g x ↦ by simp [Functor.map_comp]
      diag := fun m x ↦ (g.app m ((eqv m).symm x)).down
      diag_nat := fun {m n} f x ↦ by
        simp only [Equiv.symm_apply_apply]
        have hnat := ConcreteCategory.congr_hom (g.naturality f) ((eqv m).symm x)
        exact congrArg ULift.down hnat }
  let e : K ≅ (SSet.uliftFunctor.{u + 1, u}).obj α.toSSet :=
    NatIso.ofComponents
      (fun m ↦ Equiv.toIso
        { toFun := fun x ↦ ULift.up (eqv m x)
          invFun := fun x ↦ (eqv m).symm x.down
          left_inv := fun x ↦ (eqv m).symm_apply_apply x
          right_inv := fun x ↦ by
            rcases x with ⟨y⟩
            exact congrArg ULift.up ((eqv m).apply_symm_apply y) })
      (fun {m n} f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        change ULift.up (eqv n (K.map f x)) =
          ULift.up (eqv n (K.map f ((eqv m).symm (eqv m x))))
        rw [(eqv m).symm_apply_apply])
  have hαSmall : HasCardinalLT α.toSSet.N κ :=
    (isKappaSmall_ulift_iff α.toSSet κ).1
      (IsKappaSmall.of_mono hK e.inv)
  refine ⟨⟨α, hαSmall⟩, e, ?_⟩
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  change ULift.up ((g.app m ((eqv m).symm (eqv m x))).down) = g.app m x
  rw [(eqv m).symm_apply_apply]
  rfl

private theorem small_nerve_smallSubcomplex (K : SSet.{u + 1}) [hK : FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := by
  have hSub : Small.{u} (SmallSubcomplex K κ) := by
    have : ∀ m : SimplexCategoryᵒᵖ, Small.{u} (Set (K.obj m)) := fun m ↦
      have := hK m
      inferInstance
    refine small_of_injective
      (f := fun V : SmallSubcomplex K κ ↦ fun m : SimplexCategoryᵒᵖ ↦ V.val.obj m) ?_
    intro V₁ V₂ h
    apply Subtype.ext
    ext m x
    exact Set.ext_iff.1 (congrFun h m) x
  intro m
  rcases m with ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ n =>
    refine small_of_injective
      (f := fun f : (nerve (SmallSubcomplex K κ)).obj (op ⦋n⦌) ↦ fun i : Fin (n + 1) ↦ f.obj i) ?_
    intro f g h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (fun _ _ ↦ Subsingleton.elim _ _)

/-! ### Equivalence of the readings of accessible presheaf localization -/

/-- By HTT Proposition 5.5.1.2, for a localization `L : P(D) ⟶ C ⊣ R : C ⟶ P(D)` of presheaves on a
small quasicategory `D`, accessibility of the localization endofunctor `L ≫ R`, accessibility of
`C`, and accessibility of the right adjoint `R` are equivalent. -/
theorem isAccessiblePresheafLocalization_tfae {D : SSet.{u}} [D.Quasicategory]
    {C : SSet.{u + 1}} [C.Quasicategory]
    {L : printedPresheaves D ⟶ C} {R : C ⟶ printedPresheaves D}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R) :
    List.TFAE [
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ,
      IsIndAccessible.{u} C,
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} R κ] := by
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  tfae_have 1 → 2 := fun ⟨κ, hκ⟩ ↦
    (isIndAccessible_and_admitsSmallColimits_of_isLocalization hAdj hR
      ⟨isIndAccessible_printedPresheaves D, admitsSmallColimits_printedPresheaves D⟩
      (Or.inr ⟨κ, hκ⟩)).1
  tfae_have 2 → 3 := fun hAcc ↦ by
    obtain ⟨τ, hRτ, -⟩ := exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
      hAdj hR (isAccessibleQuasicategory_printedPresheaves D) (isIndAccessible_iff.1 hAcc)
    exact ⟨τ, hRτ⟩
  tfae_have 3 → 1 := fun ⟨κ, hRκ⟩ ↦ by
    have hColP : HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves D) κ :=
      ⟨inferInstance, hRκ.domain.isRegular, fun _ d ↦ admitsSmallColimits_printedPresheaves D d⟩
    exact ⟨κ, IsSmallKappaContinuous.comp (hAdj.isSmallKappaContinuous hColP) hRκ⟩
  tfae_finish

/-! ### Individual implications of HTT Theorem 5.5.1.1 -/

/-- `(1) ⇒ (2)` of HTT Theorem 5.5.1.1. -/
theorem hasColimitsInAllCompactSubcategories_of_presentable {C : SSet.{u + 1}} [C.Quasicategory]
    (h : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C) :
    HasColimitsInAllCompactSubcategories.{u} C :=
  ⟨h.1, fun _ hκ ↦ isKappaClosed_kappaCompactObjects.{u, u + 1} h.2 hκ⟩

/-- `(2) ⇒ (3)` of HTT Theorem 5.5.1.1. -/
theorem HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory
    {C : SSet.{u + 1}} (h : HasColimitsInAllCompactSubcategories.{u} C) :
    HasColimitsInAccessibleCompactSubcategory.{u} C := by
  obtain ⟨⟨κ, hAcc⟩, hClosed⟩ := h
  exact ⟨κ, hAcc, hClosed κ hAcc.1⟩

/-- `(3) ⇒ (4)` of HTT Theorem 5.5.1.1. -/
theorem HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation
    {C : SSet.{u + 1}} [C.Quasicategory]
    (h : HasColimitsInAccessibleCompactSubcategory.{u} C) :
    HasKappaClosedIndPresentation.{u} C := by
  obtain ⟨κ, hAcc, hClosed⟩ := h
  have hκ : κ.IsRegular := hAcc.1
  let K := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let : K.Quasicategory := fullSubcategory_quasicategory _
  have hAccQ : IsAccessibleQuasicategory.{u, u + 1} C := isIndAccessible_iff.1 ⟨κ, hAcc⟩
  obtain ⟨D, hDq, f, hf⟩ := hAccQ.exists_smallModel_kappaCompactObjects κ
  let : D.Quasicategory := hDq
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 hDq
  obtain ⟨g, hg, -, hgf⟩ := exists_homotopyInverse_local hf
  have hDClosed : IsKappaClosed D κ :=
    isKappaClosed_of_ulift (hClosed.of_categoricalEquivalences hg)
  have hAccK : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
    isIndKappaAccessible_iff.1 hAcc
  obtain ⟨hColC, B, hBq, hSmallB, fB, hfB, hCompB, hGenC⟩ := hAccK
  let : B.Quasicategory := hBq
  let jD := indYonedaEmbedding D κ hκ
  let : (indObjects D κ : SSet.{u + 1}).Quasicategory := inferInstance
  let ιK : K ⟶ C := (kappaCompactObjects.{u + 1, u, u} C κ).ι
  let fC : U.obj D ⟶ C := f ≫ ιK
  have hfCFF : SimplicialMap.IsFullyFaithful fC :=
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_of_categoricalEquivalences_local hf)
      (isFullyFaithful_fullSubcategory_ι _)
  obtain ⟨F, hF, hjF⟩ := (isFreeCocompletion_indYonedaEmbedding D hκ).exists_extension
    ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hColC) (g := fC)
    fun _ _ hm ↦ (Set.notMem_empty _ hm).elim
  have hF' : IsSmallKappaContinuous.{u + 1, u, u} F κ :=
    (preservesColimitsIndexedBy_smallFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects D hκ) F).1 hF
  have hFF : SimplicialMap.IsFullyFaithful F := isFullyFaithful_of_compact_generation
    (isSmallFilteredColimitOf_indYonedaEmbedding hκ) hF' (indYonedaEmbedding_isFullyFaithful D κ hκ)
    (isFullyFaithful_of_areHomotopic hjF.symm hfCFF)
    (isKappaCompactObject_indYonedaEmbedding D hκ) fun s ↦ by
      obtain ⟨i⟩ := nonempty_vertex_iso hjF s
      exact .of_retract (Retract.ofIso i)
        ((mem_kappaCompactObjects_obj_zero _).1 (f.app (op ⦋0⦌) s).property)
  have hfBRange : Subcomplex.range fB ≤ kappaCompactObjects.{u + 1, u, u} C κ :=
    range_le_fullSubcategory_of_vertices _ _ fun b ↦ hCompB b
  let fB' : B ⟶ K := Subcomplex.lift fB hfBRange
  have hfB'ι : fB' ≫ ιK = fB := Subcomplex.lift_ι fB hfBRange
  have hFEq : categoricalEquivalences F :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).2
      ⟨⟨fun y ↦ by
        obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
        obtain ⟨I, hISmall, hIFilt, d, q, hd, hq, ⟨iy⟩⟩ := hGenC y
        let : FunctorToTypes.Small.{u} I := hISmall
        obtain ⟨t, ht, htc⟩ := hF'.domain.exists_colimit hIFilt ((d ≫ fB' ≫ g) ≫ jD)
        have hBase : AreHomotopic (simplicialRightConeDiagram.app I ≫ t ≫ F)
            (simplicialRightConeDiagram.app I ≫ q) := by
          rw [← Category.assoc, ht, hd, Category.assoc]
          have h1 : AreHomotopic ((d ≫ fB' ≫ g) ≫ jD ≫ F) ((d ≫ fB' ≫ g) ≫ fC) :=
            hjF.comp_left (d ≫ fB' ≫ g)
          have h2 : AreHomotopic ((d ≫ fB' ≫ g) ≫ fC) (d ≫ fB) := by
            have hgf' := (hgf.comp_left (d ≫ fB')).comp_right ιK
            have hL : ((d ≫ fB') ≫ g ≫ f) ≫ ιK = (d ≫ fB' ≫ g) ≫ fC := by
              simp only [fC, Category.assoc]
            have hR : ((d ≫ fB') ≫ 𝟙 K) ≫ ιK = d ≫ fB := by
              rw [Category.comp_id, Category.assoc, hfB'ι]
            rwa [hL, hR] at hgf'
          exact h1.trans h2
        obtain ⟨i'⟩ := nonempty_iso_of_homotopic_base (hF'.preserves_colimit hIFilt t htc) hq hBase
        exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨i' ≪≫ iy⟩⟩⟩,
        (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          F).1 hFF⟩
  exact ⟨κ, D, hDq, hDClosed, F, hFEq⟩

/-- `(4) ⇒ (1)` of HTT Theorem 5.5.1.1. -/
theorem HasKappaClosedIndPresentation.isPresentable {C : SSet.{u + 1}} [C.Quasicategory]
    (h : HasKappaClosedIndPresentation.{u} C) :
    IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C := by
  obtain ⟨κ, D, hDq, hClosed, e, he⟩ := h
  let : D.Quasicategory := hDq
  refine ⟨⟨κ, hClosed.isRegular, D, hDq, e, he⟩, ?_⟩
  have hIndColim : AdmitsSmallColimits.{u, u + 1} (indObjects D κ : SSet.{u + 1}) := by
    intro K hK d
    exact admitsColimitsIndexedBy_smallShapes_indObjects hClosed (show smallShapes.{u, u + 1} K from hK) d
  intro K _ d
  exact admitsSmallColimits_of_categoricalEquivalences he hIndColim d

/-- `(1) ⇒ (5)` of HTT Theorem 5.5.1.1. -/
theorem isAccessiblePresheafLocalization_of_presentable {C : SSet.{u + 1}} [C.Quasicategory]
    (h : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C) :
    IsAccessiblePresheafLocalization.{u} C := by
  obtain ⟨D, hDq, L, R, hAdj, hR, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable
      (isPresentableQuasicategory_iff_isIndAccessible.2 h)
  let : D.Quasicategory := hDq
  have hAccLR : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ :=
    ((isAccessiblePresheafLocalization_tfae hAdj hR).out 2 1).1 h.1
  exact ⟨D, hDq, L, R, hAdj, hR, hAccLR⟩

/-- `(5) ⇒ (6)` of HTT Theorem 5.5.1.1. -/
theorem IsAccessiblePresheafLocalization.hasCompactColimitGenerators {C : SSet.{u + 1}}
    [C.Quasicategory] (h : IsAccessiblePresheafLocalization.{u} C) :
    HasCompactColimitGenerators.{u} C := by
  obtain ⟨D, hDq, L, R, hAdj, hR, κ₀, hLR⟩ := h
  let : D.Quasicategory := hDq
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hPres := isIndAccessible_and_admitsSmallColimits_of_isLocalization hAdj hR
    ⟨isIndAccessible_printedPresheaves D, admitsSmallColimits_printedPresheaves D⟩
    (Or.inr ⟨κ₀, hLR⟩)
  have hLocal : IsLocallySmallQuasicategory.{u, u + 1} C := (isIndAccessible_iff.1 hPres.1).1
  obtain ⟨κ, hRκ⟩ := ((isAccessiblePresheafLocalization_tfae hAdj hR).out 1 3).1
    (⟨κ₀, hLR⟩ : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ)
  have hκ : κ.IsRegular := hRκ.domain.isRegular
  let S : Set (C _⦋0⦌) :=
    Set.range fun a : D _⦋0⦌ ↦
      L.app (op ⦋0⦌) ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up a))
  have hSSmall : Small.{u} S := small_range _
  have hPFilt : HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves D) κ :=
    ⟨inferInstance, hκ, fun _ d ↦ admitsSmallColimits_printedPresheaves D d⟩
  have hSComp : ∀ y ∈ S, IsKappaCompactObject.{u + 1, u, u} κ y := by
    rintro y ⟨a, rfl⟩
    have haComp : IsKappaCompactObject.{u + 1, u, u} κ
        ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up a)) :=
      IsCompletelyCompact.isKappaCompactObject hPFilt (isCompletelyCompact_printedYonedaVertex a)
    exact hAdj.isKappaCompactObject_image hRκ haComp
  let P : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ S
  let FS := fullSubcategory C P
  obtain ⟨Aord⟩ := hAdj.nonempty_adjunction
  obtain ⟨ffR⟩ := hR.ordinary
  have := ffR.full
  have := ffR.faithful
  refine ⟨hLocal, hPres.2, κ, hκ, S, hSSmall, hSComp, fun x ↦ ?_⟩
  let F := R.app (op ⦋0⦌) x
  let K := printedYonedaDensityIndex D F
  have hKSmall : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall D F
  let cP : simplicialRightCone K ⟶ printedPresheaves D := printedYonedaDensityCone D F
  have hcPCol : IsColimitDiagram cP := isColimitDiagram_printedYonedaDensityCone D F
  let c : simplicialRightCone K ⟶ C := cP ≫ L
  have hcCol : IsColimitDiagram c := hAdj.isColimitDiagram_comp cP hcPCol
  have hRange : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ FS :=
    range_le_fullSubcategory_of_vertices _ _ fun k ↦ by
      have hdiag : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
          L.app (op ⦋0⦌) ((printedYonedaEmbedding D).app (op ⦋0⦌)
            ((PointwiseKanExtension.linkProjection (printedYonedaEmbedding D)
              (SSet.const F)).app (op ⦋0⦌) k)) := by
        dsimp only [c]
        rw [← Category.assoc, printedYonedaDensityCone_diagram D F]
        rfl
      rw [hdiag]
      exact ⟨((PointwiseKanExtension.linkProjection (printedYonedaEmbedding D)
        (SSet.const F)).app (op ⦋0⦌) k).down, rfl⟩
  let d : K ⟶ (FS : SSet.{u + 1}) := Subcomplex.lift (simplicialRightConeDiagram.app K ≫ c) hRange
  have hd : simplicialRightConeDiagram.app K ≫ c = d ≫ FS.ι := (Subcomplex.lift_ι _ hRange).symm
  have hApexEq : colimitConeApex c = L.app (op ⦋0⦌) F := by
    have hpt : simplicialRightConePoint.app K ≫ c = SSet.const (L.app (op ⦋0⦌) F) := by
      dsimp only [c]
      rw [← Category.assoc, printedYonedaDensityCone_apex D F, SSet.const_comp]
    exact (congrArg SSet.yonedaEquiv hpt).trans (SSet.yonedaEquiv_const _)
  have : IsIso Aord.counit := Aord.counit_isIso_of_R_fully_faithful
  have hIso : HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg HomotopyCategory.mk hApexEq) ≪≫
      (asIso Aord.counit).app (HomotopyCategory.mk x)
  exact ⟨K, hKSmall, d, c, hd, hcCol, ⟨hIso⟩⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- `(6) ⇒ (1)` of HTT Theorem 5.5.1.1. -/
theorem HasCompactColimitGenerators.isPresentable {C : SSet.{u + 1}} [C.Quasicategory]
    (h : HasCompactColimitGenerators.{u} C) :
    IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C := by
  obtain ⟨hLocal, hColim, κ, hκ, S, hSSmall, hSComp, hSGen⟩ := h
  refine ⟨isIndAccessible_iff.2 ⟨hLocal, κ, ?_⟩, hColim⟩
  have hCFilt : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun _ d ↦ hColim d⟩
  have hCKappaClosed : IsKappaClosed C κ := by
    refine ⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩
    have : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_N hκ hK
    obtain ⟨c, hbase, hcol⟩ := hColim p
    exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hbase⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let PS : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ S
  let C₀ := fullSubcategory C PS
  let : C₀.toSSet.Quasicategory := fullSubcategory_quasicategory PS
  have hC₀Small : IsEssentiallySmallQuasicategory.{u} C₀.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLocal S hSSmall
  obtain ⟨B₀, hB₀Small, hB₀q, eB₀, heB₀⟩ := hC₀Small
  let : FunctorToTypes.Small.{u} B₀ := hB₀Small
  let : B₀.Quasicategory := hB₀q
  let A : SSet.{u} := FunctorToTypes.shrink.{u} B₀
  let eShrink : (SSet.uliftFunctor.{u + 1, u}).obj A ≅ B₀ := IndAmbient.shrinkLiftIso.{u, u + 1} B₀
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj A).Quasicategory := quasicategory_of_iso eShrink.symm
  have hAq : A.Quasicategory := (quasicategory_ulift_iff A).1 inferInstance
  let eA : U.obj A ⟶ C₀.toSSet := eShrink.hom ≫ eB₀
  have heA : categoricalEquivalences eA :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eShrink.hom) heB₀
  obtain ⟨invA, -, -, hInvA⟩ := exists_homotopyInverse_local heA
  let fA : U.obj A ⟶ C := eA ≫ C₀.ι
  have hfAComp (a : (U.obj A) _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (fA.app (op ⦋0⦌) a) :=
    hSComp _ ((mem_fullSubcategory_obj_zero PS _).1 (eA.app (op ⦋0⦌) a).property)
  -- Build a `u`-small set `S'` of `κ`-compact objects containing a colimit of every `κ`-small
  -- diagram in `A`.
  have hAlphaCol (α : SmallKappaDiagram A κ) :
      ∃ q : simplicialRightCone (U.obj α.1.toSSet) ⟶ C,
        simplicialRightConeDiagram.app (U.obj α.1.toSSet) ≫ q = U.map α.1.toMap ≫ fA ∧
        IsColimitDiagram q := by
    have : FunctorToTypes.Small.{u} (U.obj α.1.toSSet) := fun _ ↦ Small.mk' Equiv.ulift
    exact hColim (U.map α.1.toMap ≫ fA)
  choose qα hqαBase hqαCol using hAlphaCol
  let gen (α : SmallKappaDiagram A κ) : C _⦋0⦌ := colimitConeApex (qα α)
  let S' : Set (C _⦋0⦌) := Set.range gen
  have hS'Small : Small.{u} S' := small_range gen
  have hS'Comp : ∀ z ∈ S', IsKappaCompactObject.{u + 1, u, u} κ z := by
    rintro z ⟨α, rfl⟩
    exact IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u} hCFilt
      ((isKappaSmall_ulift_iff α.1.toSSet κ).2 α.2) (qα α) (hqαCol α) fun k ↦ by
        rw [hqαBase α]
        exact hfAComp ((U.map α.1.toMap).app (op ⦋0⦌) k)
  let FS' := fullSubcategory C (fun z ↦ HomotopyCategory.objEquiv z ∈ S')
  have hEssSmall' : IsEssentiallySmallQuasicategory.{u} FS'.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLocal S' hS'Small
  obtain ⟨B, hBSmall, hBq, eB, heB⟩ := hEssSmall'
  let : B.Quasicategory := hBq
  let fB : B ⟶ C := eB ≫ FS'.ι
  have hfBFF : SimplicialMap.IsFullyFaithful fB :=
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_of_categoricalEquivalences_local heB)
      (isFullyFaithful_fullSubcategory_ι _)
  have hfBComp (b : B _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (fB.app (op ⦋0⦌) b) :=
    hS'Comp _ ((mem_fullSubcategory_obj_zero _ _).1 (eB.app (op ⦋0⦌) b).property)
  let Fsat := essentialImageSubcategory fB
  let : Fsat.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hToEss : categoricalEquivalences (toEssentialImage fB) :=
    categoricalEquivalences_toEssentialImage hfBFF
  obtain ⟨invF, -, -, hInvRight⟩ := exists_homotopyInverse_local hToEss
  refine ⟨hCFilt, B, hBq, hBSmall, fB, hfBFF, hfBComp, fun x ↦ ?_⟩
  obtain ⟨K, hKSmall, d, c, hcd, hcCol, ⟨hxIso⟩⟩ := hSGen x
  let : FunctorToTypes.Small.{u} K := hKSmall
  -- Replace `d : K ⟶ C₀` by `dA := d ≫ invA : K ⟶ U.obj A`.
  let dA : K ⟶ U.obj A := d ≫ invA
  have hHomBaseA : AreHomotopic (simplicialRightConeDiagram.app K ≫ c) (dA ≫ fA) := by
    rw [hcd]
    have h1 := (hInvA.symm.comp_left d).comp_right C₀.ι
    rw [Category.comp_id] at h1
    simpa only [dA, fA, Category.assoc] using h1
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl K Δ[0]
  obtain ⟨cA, hcABase, hcAHom⟩ :=
    exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K) c hHomBaseA
  have hcACol : IsColimitDiagram cA := (isColimitDiagram_iff_of_areHomotopic hcAHom).1 hcCol
  obtain ⟨hApexA⟩ := nonempty_vertex_iso hcAHom (simplicialRightConeVertex K)
  have hApexAIso : HomotopyCategory.mk (colimitConeApex cA) ≅ HomotopyCategory.mk x := by
    rw [colimitConeApex_eq_vertex cA]
    exact hApexA.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk (colimitConeApex_eq_vertex c).symm)
      ≪≫ hxIso
  -- Decompose `dA ≫ fA : K ⟶ C` along the `κ`-filtered poset of `κ`-small subcomplexes of `K`.
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily K κ)
  obtain ⟨r, hrPrefix, hrStage⟩ :=
    exists_smallSubcomplexDecompositionExtension hCKappaClosed (dA ≫ fA)
  let J : SSet.{u + 1} := nerve (SmallSubcomplex K κ)
  have hJSmall : FunctorToTypes.Small.{u} J := small_nerve_smallSubcomplex K κ
  have hJFilt : IsKappaFiltered J κ := SmallSubcomplex.isKappaFiltered_nerve hκ
  let dJ : J ⟶ C := DiagramDecomposition.nerveInclusion F ≫ r
  have hLiftConds := smallSubcomplexFamily_simplexLiftConditions K hκ
  have hRightAnod : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) :=
    DiagramDecomposition.isRightAnodyne_nerveInclusion F hLiftConds.1 hLiftConds.2
  have hExistsCol : ∃ v : (simplicialUndercategory (dA ≫ fA)) _⦋0⦌,
      (simplicialUndercategoryProjection (dA ≫ fA)).app (op ⦋0⦌) v = colimitConeApex cA ∧
        SimplicialMap.IsHInitial v := by
    let v := (simplicialUndercategoryVertexEquiv (dA ≫ fA)).symm ⟨cA, hcABase⟩
    refine ⟨v, ?_, (isInfinityColimit_iff_isHInitial _ v).1
      ((isInfinityColimit_iff_isColimitDiagram _ v).2 (by rwa [Equiv.apply_symm_apply]))⟩
    dsimp only [v]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  obtain ⟨cN, hcNApex, hcNHInit⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff F (dA ≫ fA) r hrPrefix hrStage hRightAnod
      (colimitConeApex cA)).1 hExistsCol
  let cJ : simplicialRightCone J ⟶ C := (simplicialUndercategoryVertexEquiv dJ cN).val
  have hcJBase : simplicialRightConeDiagram.app J ≫ cJ = dJ :=
    (simplicialUndercategoryVertexEquiv dJ cN).property
  have hcJCol : IsColimitDiagram cJ :=
    (isInfinityColimit_iff_isColimitDiagram dJ cN).1
      ((isInfinityColimit_iff_isHInitial dJ cN).2 hcNHInit)
  have hcJApex : colimitConeApex cJ = colimitConeApex cA := by
    have h1 : (simplicialUndercategoryProjection dJ).app (op ⦋0⦌) cN = colimitConeApex cJ := by
      have h2 := simplicialUndercategoryProjection_homEquiv dJ (SSet.yonedaEquiv.symm cN)
      have h3 := congrArg SSet.yonedaEquiv h2
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
      exact h3
    exact h1.symm.trans hcNApex
  -- Every vertex of `dJ` is equivalent to `fB(b)` for some `b : B _⦋0⦌`.
  have hdJMem (j : J _⦋0⦌) :
      ∃ b : B _⦋0⦌, Nonempty (HomotopyCategory.mk (fB.app (op ⦋0⦌) b) ≅
        HomotopyCategory.mk (dJ.app (op ⦋0⦌) j)) := by
    let V : SmallSubcomplex K κ := nerveEquiv j
    have hjEq : nerveEquiv.symm V = j := Equiv.symm_apply_apply _ _
    let qStage : simplicialRightCone (F.obj V).left ⟶ C := DiagramDecomposition.coneMap F V ≫ r
    have hqStageCol : IsColimitDiagram qStage := hrStage V
    have hqStageBase : simplicialRightConeDiagram.app (F.obj V).left ≫ qStage =
        (F.obj V).hom ≫ dA ≫ fA := by
      dsimp only [qStage]
      rw [← Category.assoc, DiagramDecomposition.simplicialRightConeDiagram_coneMap,
        Category.assoc, hrPrefix]
    have hqStageApex : colimitConeApex qStage = dJ.app (op ⦋0⦌) j := by
      rw [colimitConeApex_eq_vertex]
      dsimp only [qStage, dJ]
      have hv := DiagramDecomposition.coneMap_vertex F V
      change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F V).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj V).left)) =
        r.app (op ⦋0⦌) ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) j)
      rw [hv, ← hjEq]
      rfl
    obtain ⟨α, eV, heV⟩ := exists_smallKappaDiagram_iso hκ V.property ((F.obj V).hom ≫ dA)
    let qStage' : simplicialRightCone (U.obj α.1.toSSet) ⟶ C :=
      simplicialRightConeFunctor.map eV.inv ≫ qStage
    have hqStage'Col : IsColimitDiagram qStage' :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso eV.inv) qStage).1 hqStageCol
    have hqStage'Base : AreHomotopic (simplicialRightConeDiagram.app _ ≫ qStage')
        (simplicialRightConeDiagram.app _ ≫ qα α) := by
      have hEq : simplicialRightConeDiagram.app (U.obj α.1.toSSet) ≫ qStage' =
          simplicialRightConeDiagram.app (U.obj α.1.toSSet) ≫ qα α := by
        dsimp only [qStage']
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eV.inv, Category.assoc]
        change eV.inv ≫ simplicialRightConeDiagram.app (F.obj V).left ≫ qStage =
          simplicialRightConeDiagram.app _ ≫ qα α
        rw [hqStageBase, hqαBase α, ← Category.assoc (F.obj V).hom, ← heV, ← Category.assoc,
          Iso.inv_hom_id_assoc]
      rw [hEq]
      exact AreHomotopic.refl _
    have hqStage'Apex : colimitConeApex qStage' = dJ.app (op ⦋0⦌) j := by
      have hpt : simplicialRightConePoint.app _ ≫ qStage' =
          simplicialRightConePoint.app (F.obj V).left ≫ qStage := by
        dsimp only [qStage']
        rw [← Category.assoc, ← simplicialRightConePoint.naturality eV.inv]
        change (𝟙 Δ[0] ≫ simplicialRightConePoint.app (F.obj V).left) ≫ qStage = _
        rw [Category.id_comp]
      exact (congrArg SSet.yonedaEquiv hpt).trans hqStageApex
    obtain ⟨isoStage⟩ := nonempty_iso_of_homotopic_base (hqαCol α) hqStage'Col hqStage'Base.symm
    have hEssB := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eB).1 heB
    let vS : FS'.toSSet _⦋0⦌ := ⟨gen α, (mem_fullSubcategory_obj_zero _ _).2 (Set.mem_range_self α)⟩
    obtain ⟨b0, ⟨isoB⟩⟩ := hEssB.1.mem_essImage (HomotopyCategory.mk vS)
    let b := HomotopyCategory.objEquiv b0
    have hbEq : HomotopyCategory.mk b = b0 := HomotopyCategory.objEquiv.symm_apply_apply b0
    have isoB' : HomotopyCategory.mk (fB.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk (gen α) :=
      (mapHomotopyCategory FS'.ι).mapIso (eqToIso (congrArg (mapHomotopyCategory eB).obj hbEq) ≪≫ isoB)
    exact ⟨b, ⟨isoB' ≪≫ isoStage ≪≫ eqToIso (congrArg HomotopyCategory.mk hqStage'Apex)⟩⟩
  -- Factor `dJ` through `Fsat = essentialImageSubcategory fB` and pull back along `invF`.
  have hdJRange : Subcomplex.range dJ ≤ Fsat := by
    intro m z hz
    rw [mem_fullSubcategory_obj]
    intro a
    rcases hz with ⟨j, rfl⟩
    have h1 : C.map a.op (dJ.app m j) = dJ.app (op ⦋0⦌) (J.map a.op j) :=
      (ConcreteCategory.congr_hom (dJ.naturality a.op) j).symm
    rw [h1]
    obtain ⟨b, ⟨iso⟩⟩ := hdJMem (J.map a.op j)
    exact ⟨HomotopyCategory.mk b, ⟨iso⟩⟩
  let d₀ : J ⟶ Fsat.toSSet := Subcomplex.lift dJ hdJRange
  have hd₀ : d₀ ≫ Fsat.ι = dJ := Subcomplex.lift_ι dJ hdJRange
  let dB : J ⟶ B := d₀ ≫ invF
  have hHomBaseB : AreHomotopic (simplicialRightConeDiagram.app J ≫ cJ) (dB ≫ fB) := by
    rw [hcJBase]
    have h2 : AreHomotopic (d₀ ≫ invF ≫ toEssentialImage fB) d₀ := by
      have h' := hInvRight.comp_left d₀
      rwa [Category.comp_id] at h'
    have h3 := h2.comp_right Fsat.ι
    rw [hd₀] at h3
    have hEq : (d₀ ≫ invF ≫ toEssentialImage fB) ≫ Fsat.ι = dB ≫ fB := by
      dsimp only [dB]
      rw [Category.assoc, Category.assoc, toEssentialImage_ι, Category.assoc]
    exact (hEq ▸ h3).symm
  have : Mono (simplicialRightConeDiagram.app J) :=
    LeanFormalizations.Quasicategories.mono_inl J Δ[0]
  obtain ⟨c', hc'Base, hc'Hom⟩ :=
    exists_homotopic_extension_of_base (simplicialRightConeDiagram.app J) cJ hHomBaseB
  have hc'Col : IsColimitDiagram c' := (isColimitDiagram_iff_of_areHomotopic hc'Hom).1 hcJCol
  obtain ⟨hApex'⟩ := nonempty_vertex_iso hc'Hom (simplicialRightConeVertex J)
  have hFinalIso : HomotopyCategory.mk (c'.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
      HomotopyCategory.mk x :=
    hApex'.symm ≪≫
      eqToIso (congrArg HomotopyCategory.mk
        ((colimitConeApex_eq_vertex cJ).symm.trans hcJApex)) ≪≫
      hApexAIso
  exact ⟨J, hJSmall, hJFilt, dB, c', hc'Base, hc'Col, ⟨hFinalIso⟩⟩

/-! ### HTT Theorem 5.5.1.1 (Simpson) -/

/-- **HTT Theorem 5.5.1.1.** Let `C` be an ∞-category (in `SSet.{u + 1}`, where small means
`u`-small). The following six conditions are equivalent:
1. `C` is presentable (accessible in the sense of HTT Definition 5.4.2.1 and admits small colimits).
2. `C` is accessible, and for every regular cardinal `κ`, `C^κ` admits `κ`-small colimits.
3. There exists a regular cardinal `κ` such that `C` is `κ`-accessible and `C^κ` admits `κ`-small
   colimits.
4. There exist a regular cardinal `κ`, a small ∞-category `D` admitting `κ`-small colimits, and a
   categorical equivalence `Ind_κ(D) ⟶ C`.
5. There exists a small ∞-category `D` such that `C` is an accessible localization of `P(D)`.
6. `C` is locally small and admits small colimits, and there exist a regular cardinal `κ` and a
   small set `S` of `κ`-compact objects of `C` such that every object of `C` is a colimit of a
   small diagram taking values in the full subcategory of `C` spanned by `S`. -/
theorem simpsonPresentability_tfae (C : SSet.{u + 1}) [C.Quasicategory] :
    List.TFAE [
      IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C,
      HasColimitsInAllCompactSubcategories.{u} C,
      HasColimitsInAccessibleCompactSubcategory.{u} C,
      HasKappaClosedIndPresentation.{u} C,
      IsAccessiblePresheafLocalization.{u} C,
      HasCompactColimitGenerators.{u} C] := by
  tfae_have 1 → 2 := hasColimitsInAllCompactSubcategories_of_presentable
  tfae_have 2 → 3 :=
    HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory
  tfae_have 3 → 4 :=
    HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation
  tfae_have 4 → 1 := HasKappaClosedIndPresentation.isPresentable
  tfae_have 1 → 5 := isAccessiblePresheafLocalization_of_presentable
  tfae_have 5 → 6 := IsAccessiblePresheafLocalization.hasCompactColimitGenerators
  tfae_have 6 → 1 := HasCompactColimitGenerators.isPresentable
  tfae_finish

/-- Variant of HTT Theorem 5.5.1.1 with clause (1) expressed using the Book predicate
`IsPresentableQuasicategory`. -/
theorem isPresentableQuasicategory_tfae (C : SSet.{u + 1}) [C.Quasicategory] :
    List.TFAE [
      IsPresentableQuasicategory.{u, u + 1} C,
      HasColimitsInAllCompactSubcategories.{u} C,
      HasColimitsInAccessibleCompactSubcategory.{u} C,
      HasKappaClosedIndPresentation.{u} C,
      IsAccessiblePresheafLocalization.{u} C,
      HasCompactColimitGenerators.{u} C] := by
  have h := simpsonPresentability_tfae C
  tfae_have 1 ↔ 2 :=
    isPresentableQuasicategory_iff_isIndAccessible.trans (h.out 1 2)
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 4 ↔ 5 := h.out 4 5
  tfae_have 5 ↔ 6 := h.out 5 6
  tfae_finish

end

end HigherToposTheory.SimpsonTheorem
