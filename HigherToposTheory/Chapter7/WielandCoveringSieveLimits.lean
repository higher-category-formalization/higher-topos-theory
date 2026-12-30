module

public import HigherToposTheory.Chapter4.StrictCanonicalSections
public import HigherToposTheory.Chapter7.WielandDeckRelativeNerveSections
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter4.CofinalPushouts

/-!
# Limit cones on the actual Wieland covering sieves

The actual canonical deck restriction of the continuous-loop diagram is a
limit cone in the Book's spaces, and the cofinal finite groupoid identifies
it with the limit cone on each principal covering sieve. Every nonempty
covering sieve of the original site is principal.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.RelativeNerve HigherToposTheory.GroupRelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

/-- Inversion from the opposite native group category back to the group category. -/
def groupInverseFromOpposite (G : Type) [Group G] : (SingleObj G)ᵒᵖ ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map a := (show G from a.unop)⁻¹
  map_id _ := inv_one
  map_comp _ _ := mul_inv_rev _ _

/-- The native inversion functors are strictly inverse. -/
theorem groupInverseToFrom (G : Type) [Group G] :
    groupInverseToOpposite G ⋙ groupInverseFromOpposite G = 𝟭 (SingleObj G) := by
  fapply CategoryTheory.Functor.ext
  · intro c
    exact Subsingleton.elim _ _
  · intro c d f
    have he {x y : SingleObj G} (e : x = y) : (eqToHom e : x ⟶ y) = (1 : G) := by
      subst y
      rfl
    change (show G from f)⁻¹⁻¹ = _
    simp only [SingleObj.comp_as_mul, he, one_mul, mul_one, inv_inv]
    rfl

/-- The opposite composite is also strictly the identity. -/
theorem groupInverseFromTo (G : Type) [Group G] :
    groupInverseFromOpposite G ⋙ groupInverseToOpposite G = 𝟭 (SingleObj G)ᵒᵖ := by
  fapply CategoryTheory.Functor.ext
  · intro c
    exact Subsingleton.elim _ _
  · intro c d f
    apply Quiver.Hom.unop_inj
    have he {x y : (SingleObj G)ᵒᵖ} (e : x = y) : (eqToHom e).unop = (1 : G) := by
      subst y
      rfl
    change (show G from f.unop)⁻¹⁻¹ = _
    simp only [unop_comp, SingleObj.comp_as_mul, he, one_mul, mul_one, inv_inv]
    rfl

/-- The nerve of inversion is an actual simplicial isomorphism. -/
theorem groupInverseToOpposite_nerve_isIso (G : Type) [Group G] :
    IsIso (nerveMap (groupInverseToOpposite G)) := by
  refine ⟨⟨nerveMap (groupInverseFromOpposite G), ?_, ?_⟩⟩
  · change nerveMap (groupInverseToOpposite G ⋙ groupInverseFromOpposite G) = nerveMap (𝟭 _)
    rw [groupInverseToFrom]
  · change nerveMap (groupInverseFromOpposite G ⋙ groupInverseToOpposite G) = nerveMap (𝟭 _)
    rw [groupInverseFromTo]

variable (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : n ≤ m)

/-- The covariant group convention for the actual inclusion into the opposite
covering slice. -/
def wielandDeckToCoverSliceOp : SingleObj (singularCoverGroup p h) ⥤ (WielandCoverSlice p h)ᵒᵖ :=
  groupInverseToOpposite (singularCoverGroup p h) ⋙ (wielandDeckFunctor p h).op

/-- The actual opposite deck inclusion, including the inversion convention,
is left cofinal in the sense used by the Book's limit-cone restriction theorem. -/
theorem wielandDeckToCoverSliceOp_op_cofinal :
    IsCofinal (SSet.opFunctor.map (nerveMap (wielandDeckToCoverSliceOp p h))) := by
  let A := SingleObj (singularCoverGroup p h)
  let B := WielandCoverSlice p h
  let f : A ⥤ B := wielandDeckFunctor p h
  let eA := SSet.opFunctor.mapIso (nerveOpIso A)
  let eB := SSet.opFunctor.mapIso (nerveOpIso B)
  have hn : SSet.opFunctor.map (nerveMap f.op) ≫ eB.hom =
      eA.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map (nerveMap f)) := by
    have he := congrArg SSet.opFunctor.map (nerveMap_op_comp_nerveOpIso_hom f)
    rw [Functor.map_comp, Functor.map_comp] at he
    exact he
  have he : SSet.opFunctor.map (nerveMap f.op) = eA.hom ≫
      SSet.opFunctor.map (SSet.opFunctor.map (nerveMap f)) ≫ eB.inv := by
    apply (cancel_mono eB.hom).1
    rw [Category.assoc, Category.assoc, eB.inv_hom_id, Category.comp_id]
    exact hn
  have hf : IsCofinal (SSet.opFunctor.map (nerveMap f.op)) := by
    rw [he]
    exact (isCofinal_of_isIso eA.hom).comp
      ((wielandDeckFunctor_op_op_cofinal p h).comp (isCofinal_of_isIso eB.inv))
  let : IsIso (nerveMap (groupInverseToOpposite (singularCoverGroup p h))) := groupInverseToOpposite_nerve_isIso (singularCoverGroup p h)
  change IsCofinal (SSet.opFunctor.map (nerveMap (groupInverseToOpposite (singularCoverGroup p h)) ≫ nerveMap f.op))
  rw [Functor.map_comp]
  exact (isCofinal_of_isIso _).comp hf

/-- Limit cones in spaces reflect along the actual inverted deck inclusion
in the lifted opposite covering-slice nerve. -/
theorem wielandDeckToCoverSliceOp_limit_restrict_iff {C : SSet.{1}} [C.Quasicategory]
    (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandCoverSlice p h)ᵒᵖ)) ⟶ C) :
    IsLimitDiagram c ↔ IsLimitDiagram
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ
        SSet.uliftFunctor.{1,0}.map (nerveMap (wielandDeckToCoverSliceOp p h))) ≫ c) := by
  apply isLimitDiagram_restrict_iff_of_op_cofinal
  change IsCofinal (SSet.uliftFunctor.{1,0}.map (SSet.opFunctor.map (nerveMap (wielandDeckToCoverSliceOp p h))))
  exact (isCofinal_cofinalLift_iff _).2 (wielandDeckToCoverSliceOp_op_cofinal p h)

/-- The actual continuous deck diagram's canonical cone family is the
restriction cone used in its genuine section-space comparison. -/
theorem wielandDeckSiteCone_family (K : CompactlyGeneratedWeakHausdorff.{0}) :
    ordinaryConeFamily (wielandDeckSiteCone p h) (circleLoopSingularPresheaf p (cgForgetToTop.obj K)) =
      wielandDeckLoopConeMap p h K := by
  apply NatTrans.ext
  funext c
  change (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op =
    𝟙 _ ≫ (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op
  exact (Category.id_comp _).symm

/-- The canonical restriction cone on the genuine finite deck groupoid is a
limit cone in the Book's infinity-category of small spaces. -/
theorem wielandDeckSiteCone_isLimit (K : CompactlyGeneratedWeakHausdorff.{0}) :
    IsLimitDiagram (strictKanCone (nerveLeftCone (wielandDeckSiteCone p h))
      (circleLoopSingularPresheaf p (cgForgetToTop.obj K)) (circleLoopSingularPresheaf_kan p _)) := by
  apply (isLimitDiagram_ordinaryCone_iff_constFamily (wielandDeckSiteCone p h) _ _).2
  have he : constFamilySection (groupNerveIdentity (singularCoverGroup p h))
      (ordinaryConeFamily (wielandDeckSiteCone p h) (circleLoopSingularPresheaf p (cgForgetToTop.obj K))) =
        loopToDeckSections p h K := by
    rw [wielandDeckSiteCone_family]
    exact (constFamilySection_groupIso (singularCoverGroup p h) (wielandDeckLoopConeMap p h K)).symm
  exact (congrArg (fun f => simplicialGeometricWeakEquivalences f) he).mpr (loopToDeckSections_weak p h K)

/-- Restricting the opposite covering-slice cone to the genuine inverted deck
groupoid gives the canonical site cone. -/
theorem wielandCoverSliceCone_whisker_deck :
    (wielandCoverSliceCocone p h).op.whisker (wielandDeckToCoverSliceOp p h) =
      wielandDeckSiteCone p h := rfl

local instance : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Descent on the full opposite covering slice follows from descent on its
cofinal deck groupoid, for any strict diagram of Kan complexes. -/
theorem wielandCoverSliceCone_isLimit_of_deck
    (F : (WielandObj p)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).KanComplex)
    (hDeck : IsLimitDiagram (strictKanCone (nerveLeftCone (wielandDeckSiteCone p h)) F hF)) :
    IsLimitDiagram (strictKanCone (nerveLeftCone ((wielandCoverSliceCocone p h).op)) F hF) := by
  let A := (WielandCoverSlice p h)ᵒᵖ
  let D := SingleObj (singularCoverGroup p h)
  let Q := wielandDeckToCoverSliceOp p h
  let H := (wielandCoverSliceSource p h).op ⋙ F
  let t := ordinaryConeFamily ((wielandCoverSliceCocone p h).op) F
  let u := ordinaryConeFamily (wielandDeckSiteCone p h) F
  have ht : Functor.whiskerLeft Q t = u := rfl
  have hH (x : A) : (H.obj x).KanComplex := hF _
  have hu : simplicialGeometricWeakEquivalences
      (constFamilySection (Over.mk (𝟙 (nerve D))) u) :=
    (isLimitDiagram_ordinaryCone_iff_constFamily (wielandDeckSiteCone p h) F
      hF).1 hDeck
  let b := nerveMap Q
  let X := Over.mk (𝟙 (nerve A))
  let Y := Over.mk b
  let f : Y ⟶ X := Over.homMk b (Category.comp_id _)
  let P := relativeNerveProjection H
  have hp : leftFibrations P := leftFibrations_relativeNerveProjection H hH
  have hc : IsLeftCofinal b :=
    (isLeftCofinal_iff_isCofinal_opFunctor b).2 (wielandDeckToCoverSliceOp_op_cofinal p h)
  have hr : simplicialGeometricWeakEquivalences ((sectionSpaceFunctor P).map f.op) := by
    change simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction b P (𝟙 (nerve A)) ≫ eqToHom (congrArg (sectionSpace P) (Category.comp_id b)))
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hc.hasSimplicialHomotopyInverse_restriction hp (𝟙 _)))
      (simplicialGeometricWeakEquivalences.of_isIso _)
  let e₀ := sectionReindexIso Q H (𝟙 (nerve D))
  let e₁ := eqToIso (congrArg (sectionSpace P) (Category.id_comp b))
  let e := e₀ ≪≫ e₁
  have hu' : constFamilySection (Over.mk (𝟙 (nerve D))) (Functor.whiskerLeft Q t) =
      constFamilySection (Over.mk (𝟙 (nerve D))) u := congrArg (constFamilySection (Over.mk (𝟙 (nerve D)))) ht
  have he₀ : constFamilySection (Over.mk (𝟙 (nerve D))) u ≫ e₀.hom =
      constFamilySection (Over.mk (𝟙 (nerve D) ≫ nerveMap Q)) t :=
    (congrArg (fun g => g ≫ e₀.hom) hu'.symm).trans
      (constFamilySection_reindex Q H (𝟙 (nerve D)) t)
  have he : constFamilySection (Over.mk (𝟙 (nerve D))) u ≫ e.hom = constFamilySection Y t := by
    change constFamilySection (Over.mk (𝟙 (nerve D))) u ≫ (e₀.hom ≫ e₁.hom) = _
    exact (Category.assoc (constFamilySection (Over.mk (𝟙 (nerve D))) u) e₀.hom e₁.hom).symm.trans
      ((congrArg (fun g => g ≫ e₁.hom) he₀).trans (constFamilySection_rebase (Category.id_comp b) t))
  have hY : simplicialGeometricWeakEquivalences (constFamilySection Y t) :=
    (congrArg (fun f => simplicialGeometricWeakEquivalences f) he).mp
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hu (simplicialGeometricWeakEquivalences.of_isIso e.hom))
  apply (isLimitDiagram_ordinaryCone_iff_constFamily ((wielandCoverSliceCocone p h).op) F
    hF).2
  exact simplicialGeometricWeakEquivalences.of_postcomp (constFamilySection X t) _ hr
    ((congrArg (fun f => simplicialGeometricWeakEquivalences f) (constFamilySection_restrict f t)).mpr hY)

/-- The original continuous-loop presheaf yields a limit cone indexed by the
actual full opposite covering slice of a canonical period projection. -/
theorem wielandCoverSliceCone_isLimit (K : CompactlyGeneratedWeakHausdorff.{0}) :
    IsLimitDiagram (strictKanCone (nerveLeftCone ((wielandCoverSliceCocone p h).op))
      (circleLoopSingularPresheaf p (cgForgetToTop.obj K)) (circleLoopSingularPresheaf_kan p _)) :=
  wielandCoverSliceCone_isLimit_of_deck p h _ _ (wielandDeckSiteCone_isLimit p h K)

section ArbitrarySieve

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The literal full category of arrows in an arbitrary ordinary sieve. -/
abbrev WielandSieveSlice (S : Sieve (⟨n⟩ : WielandObj p)) :=
  ObjectProperty.FullSubcategory (fun a : Over (⟨n⟩ : WielandObj p) => S a.hom)

/-- Forget a sieve arrow to its actual source in the original site. -/
def wielandSieveSliceSource (S : Sieve (⟨n⟩ : WielandObj p)) : WielandSieveSlice S ⥤ WielandObj p :=
  ObjectProperty.ι _ ⋙ Over.forget (⟨n⟩ : WielandObj p)

/-- The cocone into the covered object, using all the actual arrows of the sieve. -/
def wielandSieveSliceCocone (S : Sieve (⟨n⟩ : WielandObj p)) : Cocone (wielandSieveSliceSource S) where
  pt := ⟨n⟩
  ι := {
    app z := z.obj.hom
    naturality z w f := by
      change f.hom.left ≫ w.obj.hom = z.obj.hom ≫ 𝟙 _
      rw [Category.comp_id]
      exact f.hom.w }

/-- The actual space-valued cone over an arbitrary original sieve, with apex
its continuous-loop value at the covered object. -/
def wielandLoopSieveCone (S : Sieve (⟨n⟩ : WielandObj p)) (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice S)ᵒᵖ)) ⟶ spaces.{0} :=
  strictKanCone (nerveLeftCone (wielandSieveSliceCocone S).op)
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)) (circleLoopSingularPresheaf_kan p _)

/-- Every covering sieve is principal. It therefore suffices to test the
canonical deck cones for all period projections onto its covered object. -/
theorem wielandSieveCone_isLimit_of_deck (S : Sieve (⟨n⟩ : WielandObj p))
    (hS : S ∈ wielandTopology p ⟨n⟩)
    (F : (WielandObj p)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).KanComplex)
    (hDeck : ∀ {m : ℕ} (h : n ≤ m),
      IsLimitDiagram (strictKanCone (nerveLeftCone (wielandDeckSiteCone p h)) F hF)) :
    IsLimitDiagram (strictKanCone (nerveLeftCone (wielandSieveSliceCocone S).op) F hF) := by
  obtain ⟨m, h, he⟩ := coverSieve_principal S hS
  subst S
  exact wielandCoverSliceCone_isLimit_of_deck p h F hF (hDeck h)

/-- The original loop-space diagram satisfies the genuine limit-cone descent
condition for every covering sieve of its actual finite quotient site. -/
theorem wielandLoopSieveCone_isLimit (S : Sieve (⟨n⟩ : WielandObj p))
    (hS : S ∈ wielandTopology p ⟨n⟩) (K : CompactlyGeneratedWeakHausdorff.{0}) :
    IsLimitDiagram (wielandLoopSieveCone S K) :=
  wielandSieveCone_isLimit_of_deck S hS _ _ (fun h => wielandDeckSiteCone_isLimit p h K)

/-- The base of the covering-sieve cone is precisely the original F′ diagram
restricted to the actual opposite sieve category and lifted in universe. -/
theorem wielandLoopSieveCone_base (S : Sieve (⟨n⟩ : WielandObj p))
    (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialLeftConeDiagram.app _ ≫ wielandLoopSieveCone S K =
      SSet.uliftFunctor.{1,0}.map ((nerveOpIso (WielandSieveSlice S)).hom ≫
        SSet.opFunctor.map (nerveMap (wielandSieveSliceSource S))) ≫
          circleLoopSpaceDiagram p (cgForgetToTop.obj K) := by
  rw [wielandLoopSieveCone, simplicialLeftConeDiagram_strictKanCone,
    simplicialLeftConeDiagram_nerveLeftCone]
  unfold circleLoopSpaceDiagram
  let U := SSet.uliftFunctor.{1,0}
  let e := nerveOpIso (WielandObj p)
  let G := wielandSieveSliceSource S
  let d := strictKanDiagramNerve (circleLoopSingularPresheaf p (cgForgetToTop.obj K))
    (circleLoopSingularPresheaf_kan p _)
  change U.map (nerveMap G.op) ≫ d =
    U.map ((nerveOpIso (WielandSieveSlice S)).hom ≫ SSet.opFunctor.map (nerveMap G)) ≫ U.map e.inv ≫ d
  rw [← Functor.map_comp_assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc, e.hom_inv_id, Category.comp_id]

end ArbitrarySieve

end HigherToposTheory.WielandProfiniteSite
