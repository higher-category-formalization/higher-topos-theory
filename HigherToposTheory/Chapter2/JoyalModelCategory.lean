module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter2.JoyalFibrancy
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.AccessibleGeometricEquivalences
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter3.MarkedCofibrations
import HigherToposTheory.Chapter5.FilteredColimitQuasicategoryReplacement
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The Joyal model category

[HTT Theorem 2.2.5.1, printed pp. 89–92](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107)
(April 2017) constructs a left proper combinatorial model structure on simplicial sets.
The weak equivalences can be tested using the cores of
the function simplicial sets on the standard simplices and their boundaries.
The test uses the literal Leibniz cotensor of a quasicategory isofibration.
Functorial quasicategory replacement and the finitely presentable shape carrying the
two inverse triangles make these tests preserve filtered colimits. Perfect model
recognition then gives the model structure with the ordinary boundary inclusions as
generating cofibrations.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isofibration_ihomMap {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : quasicategoryIsofibrations p) (K : SSet.{u}) :
    quasicategoryIsofibrations ((ihom K).map p) :=
  quasicategoryIsofibrations_leibnizCotensor hp
    (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to K) p initialIsInitial)

open scoped SSet.modelCategoryQuillen in
private theorem rlp_of_coreCotensorTests {C D : SSet.{u}} [D.Quasicategory]
    {p : C ⟶ D} (hp : quasicategoryIsofibrations p)
    (hStd : ∀ n : ℕ,
      simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom (Δ[n] : SSet.{u})).map p)))
    (hBdry : ∀ n : ℕ,
      simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom (∂Δ[n] : SSet.{u})).map p))) :
    (monomorphisms SSet).rlp p := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  let : C.Quasicategory := quasicategory_of_innerFibration p
  rw [SSet.rlp_monomorphisms]
  rintro A B _ ⟨n⟩
  let K : SSet.{u} := ∂Δ[n]
  let L : SSet.{u} := Δ[n]
  let i : K ⟶ L := (boundary n).ι
  let R := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have hi : Mono i := inferInstanceAs (Mono (boundary.{u} n).ι)
  have hR : quasicategoryIsofibrations R.π := quasicategoryIsofibrations_leibnizCotensor hp R
  have hK := isofibration_ihomMap hp K
  let : Fibration (equivalenceCoreMap ((ihom K).map p)) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ hK
  let : ((internalHom.obj (op L)).obj D).Quasicategory :=
    inferInstanceAs (((ihom L).obj D).Quasicategory)
  have hCoreK : Fibration (equivalenceCoreMap ((ihom K).map p)) := inferInstance
  have hPullback := isPullback_equivalenceCoreMap_of_fibration R.isPullback.flip hCoreK
  let : Fibration (equivalenceCoreMap R.snd) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback hPullback.flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hCoreK))
  have coreKWeak := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration
    (equivalenceCoreMap ((ihom K).map p))).2 (hBdry n)
  have hProjection : (monomorphisms SSet).rlp (equivalenceCoreMap R.snd) :=
    (monomorphisms SSet).rlp.of_isPullback hPullback.flip
      coreKWeak
  have hComp : simplicialGeometricWeakEquivalences
      (equivalenceCoreMap R.π ≫ equivalenceCoreMap R.snd) := by
    change simplicialGeometricWeakEquivalences
      (equivalenceCoreFunctor.map R.π ≫ equivalenceCoreFunctor.map R.snd)
    rw [← Functor.map_comp, R.π_snd]
    exact hStd n
  let : R.pt.Quasicategory := by
    let : InnerFibration R.snd := (innerFibration_iff R.snd).2
      (innerFibrations.of_isPullback R.isPullback
        ((innerFibration_iff _).1 ((quasicategoryIsofibrations_iff _).1 hK).1))
    exact quasicategory_of_innerFibration R.snd
  let : Fibration (equivalenceCoreMap R.π) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ hR
  apply hasLiftingProperty_of_surjective_leibnizCotensor_zero R
  apply surjective_zero_of_rlp_monomorphisms_equivalenceCoreMap
  apply (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _
    ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hProjection) hComp

/-- Categorical equivalences between quasicategories are detected by geometric weak
equivalences on the actual cores of the cotensors by simplex boundaries and
standard simplices. -/
theorem categoricalEquivalences_iff_coreCotensorTests {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    categoricalEquivalences f ↔
      (∀ n : ℕ, simplicialGeometricWeakEquivalences
        (equivalenceCoreMap ((ihom (Δ[n] : SSet.{u})).map f))) ∧
      (∀ n : ℕ, simplicialGeometricWeakEquivalences
        (equivalenceCoreMap ((ihom (∂Δ[n] : SSet.{u})).map f))) := by
  have test (K : SSet.{u}) {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
      {g : A ⟶ B} (hg : categoricalEquivalences g) :
      simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom K).map g)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hg.ihom_map K))
  refine ⟨fun hf ↦ ⟨fun _ ↦ test _ hf, fun _ ↦ test _ hf⟩, ?_⟩
  rintro ⟨hStd, hBdry⟩
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations f
  have hi : categoricalEquivalences d.i :=
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  let : InnerFibration d.p := ((quasicategoryIsofibrations_iff d.p).1 d.hp).1
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  have afterFactor (K : SSet.{u})
      (h : simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom K).map f))) :
      simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom K).map d.p)) := by
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ (test K hi)
    change simplicialGeometricWeakEquivalences
      (equivalenceCoreFunctor.map ((ihom K).map d.i) ≫
        equivalenceCoreFunctor.map ((ihom K).map d.p))
    rw [← Functor.map_comp, ← Functor.map_comp, d.fac]
    exact h
  have hp := rlp_of_coreCotensorTests d.hp
    (fun n ↦ afterFactor _ (hStd n)) (fun n ↦ afterFactor _ (hBdry n))
  rw [← d.fac]
  exact categoricalEquivalences.comp_mem _ _ hi (categoricalEquivalence_of_rlp_monomorphisms hp)

private abbrev inverseSimplex : coherentIso.{u} _⦋3⦌ :=
  ComposableArrows.mk₃ WalkingIso.iso.hom WalkingIso.iso.inv WalkingIso.iso.hom

private abbrev inverseComplex : coherentIso.{u}.Subcomplex :=
  Subcomplex.ofSimplex inverseSimplex

private theorem homInv_mem_inverseComplex :
    coherentIso.homInvId.{u}.simplex ∈ inverseComplex.obj (op ⦋2⦌) := by
  apply (Subcomplex.mem_ofSimplex_obj_iff _ _).2
  exact ⟨SimplexCategory.δ 3, ComposableArrows.ext₂ rfl rfl rfl rfl rfl⟩

private theorem invHom_mem_inverseComplex :
    coherentIso.invHomId.{u}.simplex ∈ inverseComplex.obj (op ⦋2⦌) := by
  apply (Subcomplex.mem_ofSimplex_obj_iff _ _).2
  exact ⟨SimplexCategory.δ 0, ComposableArrows.ext₂ rfl rfl rfl rfl rfl⟩

private abbrev inverseComplexEdge :=
  coherentIso.hom.{u}.toSubcomplex inverseComplex
    (by rw [← coherentIso.homInvId.d₂]; exact inverseComplex.map _ homInv_mem_inverseComplex)

private def inverseComplexInvStruct : inverseComplexEdge.{u}.InvStruct where
  inv := coherentIso.inv.toSubcomplex inverseComplex
    (by rw [← coherentIso.homInvId.d₀]; exact inverseComplex.map _ homInv_mem_inverseComplex)
  homInvId := by
    exact (coherentIso.homInvId.toSubcomplex inverseComplex homInv_mem_inverseComplex).ofEq
      rfl rfl rfl
  invHomId := by
    exact (coherentIso.invHomId.toSubcomplex inverseComplex invHom_mem_inverseComplex).ofEq
      rfl rfl rfl

-- The two triangles witnessing that an edge is invertible lie in the
-- subcomplex spanned by a single alternating 3-simplex of the coherent interval.
private theorem exists_filtered_stage_with_inverse {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    [c.pt.Quasicategory] (j : J) (x : (F.obj j) _⦋1⦌)
    (hx : Nonempty (Edge.mk' ((c.ι.app j).app (op ⦋1⦌) x)).InvStruct) :
    ∃ (k : J) (f : j ⟶ k), Nonempty (Edge.mk' ((F.map f).app (op ⦋1⦌) x)).InvStruct := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff J).2 inferInstance
  let edge : (Δ[1] : SSet.{u}) ⟶ (inverseComplex : SSet.{u}) :=
    SSet.yonedaEquiv.symm inverseComplexEdge.edge
  let d := SSet.yonedaEquiv.symm ((c.ι.app j).app (op ⦋1⦌) x)
  have hd : Nonempty (Edge.mk' (SSet.yonedaEquiv d)).InvStruct := by
    dsimp only [d]
    rwa [Equiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (X := c.pt) d).mp hd
  obtain ⟨k, a, ha⟩ := exists_factor_of_isKappaSmall hc
    ((isKappaSmall_aleph0_iff (inverseComplex : SSet.{u})).2 inferInstance)
    (inverseComplex.ι ≫ g)
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)
  have hEq : (E.mapCocone c).ι.app j x = (E.mapCocone c).ι.app k (SSet.yonedaEquiv (edge ≫ a)) := by
    change (c.ι.app j).app _ x = (c.ι.app k).app _ (SSet.yonedaEquiv (edge ≫ a))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ha, ← Category.assoc]
    have hEdge : edge ≫ inverseComplex.ι = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hEdge, hg]
    change _ = SSet.yonedaEquiv d
    rw [Equiv.apply_symm_apply]
  obtain ⟨l, f, b, h⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves E hc)).mp hEq
  refine ⟨l, f, ⟨(inverseComplexInvStruct.map (a ≫ F.map b)).ofEq ?_⟩⟩
  change (a ≫ F.map b).app _ inverseComplexEdge.edge = (F.map f).app _ x
  change (F.map f).app _ x = (F.map b).app _ (SSet.yonedaEquiv (edge ≫ a)) at h
  rw [h, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv edge = _ from Equiv.apply_symm_apply _ _]
  rfl

-- The proof follows the degreewise comparison in SmallFunctorCoreColimits.
-- Here the inverse witness above permits every small filtered indexing category.
private noncomputable def coreColimitOfFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) : IsColimit (equivalenceCoreFunctor.mapCocone c) := by
  let : c.pt.Quasicategory := quasicategory_of_filtered_isColimit hc hF
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff J).2 inferInstance
  apply evaluationJointlyReflectsColimits
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  change IsColimit (E.mapCocone (equivalenceCoreFunctor.mapCocone c))
  have hE := isColimitOfPreserves E hc
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro z
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hE z.val
    change (c.ι.app j).app n y = z.val at hy
    have edgeAtStage (θ : ⦋1⦌ ⟶ n.unop) :
        ∃ (k : J) (f : j ⟶ k),
          Nonempty (Edge.mk' ((F.map f).app (op ⦋1⦌) ((F.obj j).map θ.op y))).InvStruct := by
      apply exists_filtered_stage_with_inverse hc
      rw [NatTrans.naturality_apply, hy]
      exact z.property θ
    choose k f hf using edgeAtStage
    obtain ⟨m, a, b, hb⟩ := IsCardinalFiltered.wideSpan f
      (hasCardinalLT_of_finite _ Cardinal.aleph0.{u} le_rfl)
    have hm (θ : ⦋1⦌ ⟶ n.unop) :
        Nonempty (Edge.mk' ((F.obj m).map θ.op ((F.map b).app n y))).InvStruct := by
      obtain ⟨t⟩ := hf θ
      refine ⟨(t.map (F.map (a θ))).ofEq ?_⟩
      change (F.map (a θ)).app _ ((F.map (f θ)).app _ ((F.obj j).map θ.op y)) = _
      change _ = (F.obj m).map θ.op ((F.map b).app n y)
      rw [← NatTrans.naturality_apply]
      simpa only [Functor.map_comp, NatTrans.comp_app, types_comp_apply] using
        congrArg (fun l : j ⟶ m ↦ (F.map l).app _ ((F.obj j).map θ.op y)) (hb θ)
    refine ⟨m, ⟨(F.map b).app n y, hm⟩, ?_⟩
    apply Subtype.ext
    change z.val = (c.ι.app m).app n ((F.map b).app n y)
    rw [← types_comp_apply, ← NatTrans.comp_app, c.w, hy]
  · intro j k x y h
    have h' : (E.mapCocone c).ι.app j x.val = (E.mapCocone c).ι.app k y.val :=
      congrArg Subtype.val h
    obtain ⟨l, f, g, he⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ hE).mp h'
    exact ⟨l, f, g, Subtype.ext he⟩

private noncomputable abbrev coreTest (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  filteredColimitQuasicategoryReplacement ⋙ ihom K ⋙ equivalenceCoreFunctor

private instance (K : SSet.{u}) [K.Finite] :
    PreservesFilteredColimitsOfSize.{u, u} (coreTest K) where
  preserves_filtered_colimits J _ _ := by
    let R := filteredColimitQuasicategoryReplacement.{u}
    let : PreservesColimitsOfShape J R := preservesColimitsOfShape_filteredColimitQuasicategoryReplacement
    constructor
    intro F
    constructor
    intro c hc
    exact ⟨coreColimitOfFiltered (isColimitOfPreserves (R ⋙ ihom K) hc)
      (fun j ↦ inferInstanceAs (((ihom K).obj (R.obj (F.obj j))).Quasicategory))⟩

private abbrev testWeight : ℕ ⊕ ℕ → SSet.{u} :=
  Sum.elim (fun n ↦ Δ[n]) (fun n ↦ ∂Δ[n])

private instance (i : ℕ ⊕ ℕ) : (testWeight.{u} i).Finite := by
  cases i with
  | inl n => exact inferInstanceAs ((Δ[n] : SSet.{u}).Finite)
  | inr n => exact inferInstanceAs ((∂Δ[n] : SSet.{u}).Finite)

private theorem categoricalEquivalences_iff_coreTests {X Y : SSet.{u}} (f : X ⟶ Y) :
    categoricalEquivalences f ↔
      ∀ i : ℕ ⊕ ℕ, simplicialGeometricWeakEquivalences ((coreTest (testWeight i)).map f) := by
  let R := filteredColimitQuasicategoryReplacement.{u}
  let η := filteredColimitQuasicategoryReplacementUnit.{u}
  have hX : categoricalEquivalences (η.app X) :=
    (innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit X).categoricalEquivalence
  have hY : categoricalEquivalences (η.app Y) :=
    (innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit Y).categoricalEquivalence
  have hNat : f ≫ η.app Y = η.app X ≫ R.map f := η.naturality f
  have hR : categoricalEquivalences f ↔ categoricalEquivalences (R.map f) := by
    constructor
    · intro hf
      apply categoricalEquivalences.of_precomp _ _ hX
      rw [← hNat]
      exact categoricalEquivalences.comp_mem _ _ hf hY
    · intro hf
      apply categoricalEquivalences.of_postcomp _ _ hY
      rw [hNat]
      exact categoricalEquivalences.comp_mem _ _ hX hf
  rw [hR, categoricalEquivalences_iff_coreCotensorTests]
  exact ⟨fun ⟨hStd, hBdry⟩ ↦ Sum.rec hStd hBdry, fun h ↦ ⟨fun n ↦ h (.inl n), fun n ↦ h (.inr n)⟩⟩

/-- The categorical equivalences are closed under arbitrary small filtered colimits of arrows. -/
theorem categoricalEquivalences_of_isColimit_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Arrow SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, categoricalEquivalences (F.obj j).hom) : categoricalEquivalences c.pt.hom := by
  apply (categoricalEquivalences_iff_coreTests _).2
  intro i
  let T := coreTest (testWeight.{u} i)
  let τ := Functor.whiskerRight (Functor.whiskerLeft F Arrow.leftToRight) T
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact isIso_toKanHomotopyCategory_map_of_filtered_isColimit τ
    (isColimitOfPreserves (Arrow.leftFunc ⋙ T) hc)
    (isColimitOfPreserves (Arrow.rightFunc ⋙ T) hc)
    (T.map c.pt.hom)
    (fun j ↦ by
      change T.map (c.ι.app j).left ≫ T.map c.pt.hom =
        T.map (F.obj j).hom ≫ T.map (c.ι.app j).right
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact T.congr_map (Arrow.w (c.ι.app j)))
    (fun j ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((categoricalEquivalences_iff_coreTests _).1 (hF j) i))

/-- The full subcategory of categorical equivalences in the simplicial arrow category is
accessible. The tests use actual maps between the cores of finite cotensors. -/
theorem isAccessibleSubcategory_categoricalEquivalences :
    IsAccessibleSubcategory.{u} (fun A : Arrow SSet.{u} ↦ categoricalEquivalences A.hom) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalAccessibleCategory (Arrow SSet.{u}) Cardinal.aleph0.{u} :=
    Comma.isCardinalAccessibleCategory (𝟭 SSet.{u}) (𝟭 SSet.{u}) Cardinal.aleph0.{u}
  let T (i : ULift.{u} (ℕ ⊕ ℕ)) := coreTest (testWeight.{u} i.down)
  let (i : ULift.{u} (ℕ ⊕ ℕ)) : PreservesFilteredColimitsOfSize.{u, u} ((T i).mapArrow) :=
    { preserves_filtered_colimits := fun J _ _ ↦ by
        refine ⟨fun {_} ↦ ⟨fun {_} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
        · exact isColimitOfPreserves (Arrow.leftFunc ⋙ T i) h
        · exact isColimitOfPreserves (Arrow.rightFunc ⋙ T i) h }
  have eqTest : (fun A : Arrow SSet.{u} ↦ categoricalEquivalences A.hom) =
      (fun A : Arrow SSet.{u} ↦ ∀ i, simplicialGeometricWeakEquivalences (((T i).mapArrow).obj A).hom) := by
    funext A
    apply propext
    rw [categoricalEquivalences_iff_coreTests]
    exact ⟨fun h i ↦ h i.down, fun h i ↦ h ⟨i⟩⟩
  rw [eqTest]
  exact isAccessibleSubcategory_of_geometricWeakEquivalenceTests.{u} (fun i ↦ (T i).mapArrow)

/-- Categorical equivalences are a perfect class in the sense of HTT A.2.6.12. -/
theorem isPerfectMorphismClass_categoricalEquivalences :
    IsPerfectMorphismClass.{u} categoricalEquivalences.{u} := by
  refine ⟨isomorphisms_le_of_containsIdentities _, inferInstance,
    fun hc h ↦ categoricalEquivalences_of_isColimit_filtered hc h, ?_⟩
  obtain ⟨κ, _, hκ⟩ := isAccessibleSubcategory_categoricalEquivalences.{u}
  obtain ⟨Q, hQ, hW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
  refine ⟨Q, hQ, hW, fun A hA ↦ ?_⟩
  obtain ⟨J, hJ, hFiltered, h⟩ := hGen A hA
  let : PartialOrder J := hJ
  exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J κ, h⟩

/-- The Joyal model structure on simplicial sets, with its actual weak-equivalence and
fibration classes. The two small generating families are the boundary inclusions
and a family furnished by perfect model recognition. -/
theorem exists_joyalModelCategory :
    ∃ M : ModelCategory SSet.{u}, letI := M
      IsLeftProper SSet.{u} ∧ IsLocallyPresentable.{u} SSet.{u} ∧
        cofibrations SSet.{u} = monomorphisms SSet.{u} ∧
        weakEquivalences SSet.{u} = categoricalEquivalences.{u} ∧
        fibrations SSet.{u} = categoricalFibrations.{u} ∧
        cofibrations SSet.{u} = weakSaturation.{u} SSet.modelCategoryQuillen.I.{u} ∧
        ∃ (J : MorphismProperty SSet.{u}) (_ : IsSmall.{u} J),
          trivialCofibrations SSet.{u} = weakSaturation.{u} J := by
  let I := SSet.modelCategoryQuillen.I.{u}
  let W := categoricalEquivalences.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} I := isSmall_ofHoms _
  have hGen : weakSaturation.{u} I = monomorphisms SSet.{u} := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, boundary_rlp_llp_eq_monomorphisms]
  have hPush : I ≤ preservesWeakEquivalencesAfterPushout W := by
    intro X Y f hf X' Y' X'' Y'' a b i g g' i' first second hg
    let : Mono i := (monomorphisms SSet.{u}).of_isPushout first.flip
      (SSet.modelCategoryQuillen.I_le_monomorphisms _ hf)
    exact categoricalEquivalences_of_isPushout_of_mono second.flip hg
  have hTriv : I.rlp ≤ W := by
    rw [← SSet.rlp_monomorphisms]
    exact fun _ _ _ h ↦ categoricalEquivalence_of_rlp_monomorphisms h
  obtain ⟨M, hProper, hCof, hW, hFib, hTrivGen⟩ :=
    exists_leftProper_combinatorialModelCategory_of_perfect W I
      isPerfectMorphismClass_categoricalEquivalences hPush hTriv
  exact ⟨M, hProper, inferInstance, hCof.trans hGen, hW, hFib.trans (congrArg (fun V ↦
    (V ⊓ W).rlp) hGen), hCof, hTrivGen⟩

/-- The chosen Joyal model structure. Install it locally to avoid changing the
Kan–Quillen interpretation of simplicial sets. -/
@[instance_reducible]
noncomputable def joyalModelCategory : ModelCategory SSet.{u} :=
  exists_joyalModelCategory.{u}.choose

/-- The classes of the chosen Joyal model structure are the literal simplicial
monomorphisms, categorical equivalences, and categorical fibrations. -/
theorem joyalModelCategory_classes : letI := joyalModelCategory.{u}
    cofibrations SSet.{u} = monomorphisms SSet.{u} ∧
      weakEquivalences SSet.{u} = categoricalEquivalences.{u} ∧
      fibrations SSet.{u} = categoricalFibrations.{u} :=
  ⟨exists_joyalModelCategory.{u}.choose_spec.2.2.1,
    exists_joyalModelCategory.{u}.choose_spec.2.2.2.1,
    exists_joyalModelCategory.{u}.choose_spec.2.2.2.2.1⟩

/-- The chosen Joyal model structure is left proper. -/
theorem joyalModelCategory_isLeftProper : letI := joyalModelCategory.{u}
    IsLeftProper SSet.{u} :=
  exists_joyalModelCategory.{u}.choose_spec.1

/-- The weak equivalences of the Joyal model are exactly the maps whose
coherent realization is an equivalence of simplicial categories. -/
theorem joyalModelCategory_weakEquivalences_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    letI := joyalModelCategory.{u}
    weakEquivalences SSet.{u} f ↔ SimplicialMap.IsCategoricalEquivalence f := by
  rw [joyalModelCategory_classes.{u}.2.1]
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).symm

end HigherToposTheory
