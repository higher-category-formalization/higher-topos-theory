module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FibrewisePathObject
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RelativeCoskeletonFactorization
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# The connective-truncated factorization of maps of spaces

Every map of spaces factors as an `(n + 1)`-connective map followed by an `n`-truncated map, for
every `n ≥ -2`. These are the factorizations in [HTT Example
5.2.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391) for the ∞-topos of spaces.

The factorization is the relative coskeleton of a Kan fibration
(`exists_connective_truncated_factorization_spaces`). Its first map has the right lifting property
against `∂Δ[k] ⟶ Δ[k]` for `k ≤ n + 1`, up to equivalence. We show by induction on `m` that a Kan
fibration with this lifting property for `k ≤ m` is `m`-connective, with the fibrewise path object
in place of the diagonal.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms kanComplex_standardPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The ∞-topos of presheaves on a small ∞-category -/

private theorem isQuasicategoryLeftAdjoint_of_iso {X Y : SSet.{u}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem isLeftExact_iso_hom {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) : IsLeftExact e.hom := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.hom))

private theorem isInfinityTopos_of_presheavesIso {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}}
    [X.Quasicategory] (i : presheaves C ≅ X) : IsInfinityTopos.{u, u + 1} X := by
  let j : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C := uliftFunctorSelfIso.{u + 1} _
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ X := j ≪≫ i
  refine ⟨C, inferInstance, e.hom, e.inv, isQuasicategoryLeftAdjoint_of_iso e, ?_,
    isLeftExact_iso_hom e, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ j.hom)
      change simplicialRightCone K ⟶ presheaves C at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ j.hom at hc
      refine ⟨c ≫ j.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, j.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private theorem connectivityAmbient_spaces : ConnectivityAmbient spaces.{u} := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  exact (isInfinityTopos_of_presheavesIso presheaves.pointIso).connectivityAmbient

/-! ### Connective fibrations -/

private theorem isIso_homMk_of_rlp {X Y : KanCat.{u}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.hom) :
    IsIso (homMk (spacesEdgeOfHom p)) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  exact isIso_homMk_spacesEdgeOfHom p (hasSimplicialHomotopyInverse_of_rlp_monomorphisms p.hom hp)

private theorem isEffectiveEpimorphism_spacesEdgeOfHom {X Y : KanCat.{u}} (q : X ⟶ Y)
    (h : HasLiftingProperty (boundary.{u} 0).ι q.hom) :
    IsEffectiveEpimorphism (spacesEdgeOfHom q) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  have e := spacesEdge_eq_spacesEdgeOfHom q.hom
  refine e ▸ (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ q.hom).2 fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  let a : (∂Δ[0] : SSet.{u}) ⟶ X.obj :=
    (Subcomplex.eqToIso boundary_zero).hom ≫ Subcomplex.isInitialBot.to _
  have sq : CommSq a (boundary.{u} 0).ι q.hom (SSet.yonedaEquiv.symm y) := ⟨boundary.hom_ext₀⟩
  refine ⟨SSet.π₀.mk (SSet.yonedaEquiv sq.lift), ?_⟩
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- **Recognition of `m`-connective maps of spaces.** A Kan fibration of Kan complexes which has the
right lifting property against `∂Δ[k] ⟶ Δ[k]` for all `k ≤ m` is an `m`-connective morphism of the
∞-topos of spaces. The lifting property says that the homotopy fibres are nonempty and that their
homotopy groups in degrees less than `m` are trivial. -/
private theorem isNConnective_spacesEdgeOfHom_of_fibration {X Z : KanCat.{u}} (q : X ⟶ Z)
    [Fibration q.hom] (m : ℕ) (h : ∀ k ≤ m, HasLiftingProperty (boundary.{u} k).ι q.hom) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdgeOfHom q) := by
  have hC := connectivityAmbient_spaces.{u}
  let := hC.quasicategory
  induction m generalizing X Z with
  | zero =>
    exact (isNConnective_zero_iff _).2 (isEffectiveEpimorphism_spacesEdgeOfHom q (h 0 le_rfl))
  | succ m ih =>
    let : X.obj.KanComplex := X.property
    let : Z.obj.KanComplex := Z.property
    obtain ⟨P, d, s, hP, hd, hsd, ht, hlift⟩ := exists_fibrewisePathObject q.hom
    have hpb := IsPullback.of_hasPullback q.hom q.hom
    have hQ : (pullback q.hom q.hom).KanComplex := kanComplex_of_isPullback hpb
    let Q' : KanCat.{u} := KanCat.of (pullback q.hom q.hom)
    let P' : KanCat.{u} := KanCat.of P
    let q₁ : Q' ⟶ X := ObjectProperty.homMk (pullback.fst q.hom q.hom)
    let q₂ : Q' ⟶ X := ObjectProperty.homMk (pullback.snd q.hom q.hom)
    let d' : P' ⟶ Q' := ObjectProperty.homMk d
    let s' : X ⟶ P' := ObjectProperty.homMk s
    have hsd' : s' ≫ d' ≫ q₁ = 𝟙 X := by
      ext1
      change s ≫ d ≫ pullback.fst q.hom q.hom = 𝟙 _
      rw [← Category.assoc, hsd, pullback.lift_fst]
    have hid : homMk (spacesEdgeOfHom s') ≫ homMk (spacesEdgeOfHom (d' ≫ q₁)) = 𝟙 _ := by
      rw [← homMk_spacesEdgeOfHom_comp, hsd', homMk_spacesEdgeOfHom_id]
    have : IsIso (homMk (spacesEdgeOfHom (d' ≫ q₁))) := isIso_homMk_of_rlp _ ht
    have hs : IsIso (homMk (spacesEdgeOfHom s')) := by
      rw [← IsIso.eq_comp_inv, Category.id_comp] at hid
      rw [hid]
      infer_instance
    have : Fibration d'.hom := hd
    have hdm := ih d' (hlift m h)
    refine (hC.isNConnective_succ_iff_of_isPullbackSquare
      (isPullbackSquare_strictKanSquareNerve _ _ _ _ hpb)
      (isSquareWithSides_strictKanSquareNerve q₁ q₂ q q hpb.w) (δ := spacesEdgeOfHom (s' ≫ d'))
      ?_ m).2 ⟨isEffectiveEpimorphism_spacesEdgeOfHom q (h 0 (Nat.zero_le _)),
        hC.isNConnective_comp (homMk_spacesEdgeOfHom_comp s' d').symm
          (isNConnective_of_isIso _ hs _) hdm⟩
    rw [← homMk_spacesEdgeOfHom_comp, Category.assoc, hsd', homMk_spacesEdgeOfHom_id]

/-! ### Truncated fibrations -/

private theorem isTruncatedMorphism_spacesEdgeOfHom_of_hasLiftingProperty {X Z : KanCat.{u}}
    (p : X ⟶ Z) [Fibration p.hom] (n : ℤ)
    (h : ∀ k : ℕ, n + 1 < k → HasLiftingProperty (boundary.{u} k).ι p.hom) :
    IsTruncatedMorphism n (spacesEdgeOfHom p) := by
  let : X.obj.KanComplex := X.property
  let : Z.obj.KanComplex := Z.property
  have e := spacesEdge_eq_spacesEdgeOfHom p.hom
  refine e ▸ (isTruncatedMorphism_spacesEdge_iff n p.hom).2
    ((isTruncatedKanMap_iff_of_fibration n p.hom).2 fun z ↦ ?_)
  have hpb := IsPullback.of_hasPullback p.hom (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback p.hom (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj)).KanComplex :=
    kanComplex_of_isPullback hpb
  refine (isHomotopyTruncated_iff_exists_simplex_extension n).2 fun k hk a ↦ ?_
  have := h k hk
  have := hpb.hasLiftingProperty (boundary.{u} k).ι
  have sq : CommSq a (boundary.{u} k).ι
      (pullback.snd p.hom (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj))
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-! ### The factorization -/

/-- **Factorizations for HTT Example 5.2.8.16** in the ∞-topos of spaces. For `n ≥ -2`, every
morphism of the ∞-category of spaces is the composition of an `(n + 1)`-connective morphism and an
`n`-truncated morphism. -/
theorem exists_connective_truncated_factorization_spaces {n : ℤ} (hn : -2 ≤ n)
    {x y : spaces.{u} _⦋0⦌} (f : Edge x y) :
    ∃ (z : spaces.{u} _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      IsNConnective (connectivityDegreeOfInt (n + 1)) g ∧ IsTruncatedMorphism n p := by
  have hC := connectivityAmbient_spaces.{u}
  let := hC.quasicategory
  obtain rfl | hn := hn.eq_or_lt
  · refine ⟨y, f, Edge.id y, by rw [HomotopyCategory.homMk_id, Category.comp_id], ?_, ?_⟩
    · rw [connectivityDegreeOfInt_of_neg (by decide)]
      exact isNConnective_bot f
    · rw [isTruncatedMorphism_neg_two_iff_isIso, HomotopyCategory.homMk_id]
      infer_instance
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 1 = m := ⟨(n + 1).toNat, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, spaces.ofKan X = x := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = y := spaces.vertexEquiv.symm.surjective y
  let φ : X ⟶ Y := spacesHom f
  have hφ : spacesEdgeOfHom φ = f := spacesEdgeOfHom_spacesHom f
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  -- The relative coskeleton of a replacement of `φ` by a Kan fibration.
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty φ.hom
  let : R.obj.KanComplex := R.kanComplex_obj
  obtain ⟨Z, g, p, hgp, hp, hg, hlift⟩ := exists_relativeCoskeletonFactorization R.p m
  let : Z.KanComplex := isFibrant_of_fibration p
  obtain ⟨S⟩ := KanFibrationReplacement.nonempty g
  let : S.obj.KanComplex := S.kanComplex_obj
  let i₁ : X ⟶ KanCat.of R.obj := ObjectProperty.homMk R.i
  let i₂ : KanCat.of R.obj ⟶ KanCat.of S.obj := ObjectProperty.homMk S.i
  let q : KanCat.of S.obj ⟶ KanCat.of Z := ObjectProperty.homMk S.p
  let p' : KanCat.of Z ⟶ Y := ObjectProperty.homMk p
  have h₁ : IsIso (homMk (spacesEdgeOfHom i₁)) :=
    isIso_homMk_spacesEdgeOfHom i₁ R.hasSimplicialHomotopyInverse
  have h₂ : IsIso (homMk (spacesEdgeOfHom i₂)) :=
    isIso_homMk_spacesEdgeOfHom i₂ S.hasSimplicialHomotopyInverse
  have hq : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdgeOfHom q) :=
    have : Fibration q.hom := S.fibration
    isNConnective_spacesEdgeOfHom_of_fibration q m fun k hk ↦
      S.hasLiftingProperty_boundary hg hk
  refine ⟨_, spacesEdgeOfHom (i₁ ≫ i₂ ≫ q), spacesEdgeOfHom p', ?_, ?_, ?_⟩
  · rw [← homMk_spacesEdgeOfHom_comp, ← hφ]
    congr 2
    ext1
    change (R.i ≫ S.i ≫ S.p) ≫ p = φ.hom
    rw [S.fac, Category.assoc, hgp, R.fac]
  · rw [hm, connectivityDegreeOfInt_natCast]
    exact hC.isNConnective_comp (homMk_spacesEdgeOfHom_comp _ _).symm
      (isNConnective_of_isIso _ h₁ _) (hC.isNConnective_comp (homMk_spacesEdgeOfHom_comp _ _).symm
        (isNConnective_of_isIso _ h₂ _) hq)
  · have : Fibration p'.hom := hp
    exact isTruncatedMorphism_spacesEdgeOfHom_of_hasLiftingProperty p' n fun k hk ↦
      hlift k (by omega)

end

end HigherToposTheory
