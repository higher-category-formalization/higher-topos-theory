module

public import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
public import HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses
public import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory

/-!
# Nonabelian derived functors and total derived functors

This file proves HTT Remark 5.2.4.7 (April 2017, PDF p. 372). A simplicial Quillen adjunction
`F ⊣ G` between simplicial model categories `C` and `D` gives an adjunction between `N(C°)` and
`N(D°)`, by HTT Proposition 5.2.4.6. On homotopy categories its two functors are the total derived
functors of `F` and `G`.

## Main definitions and results

- `foldFunctor`: the enriched functor from the collage to `D` given by `F` and the identity. It
  induces `collageToLocalization`, a functor from the homotopy category of the nerve of the collage
  to the localization of `D` at the weak equivalences.
- `leftCylinderHom`, `rightCylinderHom`: the functors `f` and `g` come with edges `x ⟶ f x` and
  `g y ⟶ y` in the nerve of the collage, that is, with morphisms `F x ⟶ f x` and `F (g y) ⟶ y`.
- `exists_derivedFunctor_comparison`: the comparison for all functors `f` and `g` associated to the
  correspondence of HTT 5.2.4.6. It is given by the morphisms above, and it carries the adjunction
  `IntervalCorrespondence.homotopyAdjunction` between `hf` and `hg`, which the adjunction of
  ∞-categories induces, to the derived adjunction.
- `exists_isUnit_homotopyAdjunction`: the unit of this adjunction between `hf` and `hg` is the class
  of a unit transformation in the sense of HTT 5.2.2.7.
- `exists_derivedFunctor_comparison_onNerves`: the same for the literal nerves, if the objects of
  `C` and `D` lie in one universe.

`HigherToposTheory.Chapter5.DerivedQuillenReplacementComparison` compares the total derived functors
with chosen fibrant and cofibrant replacements. It works in the model categories only, without the
functors `f` and `g`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CollageComparison
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u v w a

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] (F : EnrichedFunctor V C D)

omit [EnrichedCategory V C] [EnrichedCategory V D] [ModelCategory (U C)] [ModelCategory (U D)] in
private theorem comp_id_eq_id_tensorHom_id_comp {X Y Z : V} (m : X ⊗ Y ⟶ Z) :
    m ≫ 𝟙 Z = (𝟙 X ⊗ₘ 𝟙 Y) ≫ m := by
  simp

/-- The enriched functor from the collage of `F` to the target category which is `F` on the source
block, the inclusion on the target block, and the identity on the mixed Homs. -/
@[expose] def foldFunctor : EnrichedFunctor V (Collage F) D where
  obj x := Sum.elim F.obj id x.val
  map
    | ⟨.inl c, _⟩, ⟨.inl c', _⟩ => F.map c c'
    | ⟨.inl c, _⟩, ⟨.inr d, _⟩ => 𝟙 (F.obj c ⟶[V] d)
    | ⟨.inr _, _⟩, ⟨.inl _, _⟩ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | ⟨.inr d, _⟩, ⟨.inr d', _⟩ => 𝟙 (d ⟶[V] d')
  map_id := by
    rintro ⟨c | d, _⟩
    · exact F.map_id c
    · exact Category.comp_id _
  map_comp := by
    rintro ⟨a | a, _⟩ ⟨b | b, _⟩ ⟨c | c, _⟩
    · exact F.map_comp a b c
    · exact (Category.comp_id _).trans (congrArg (· ≫ eComp V (F.obj a) (F.obj b) c)
        (tensorHom_id (F.map a b) (F.obj b ⟶[V] c)).symm)
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact g.property.elim
    · exact comp_id_eq_id_tensorHom_id_comp _
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact f.property.elim
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact f.property.elim
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact g.property.elim
    · exact comp_id_eq_id_tensorHom_id_comp _

variable {F} {G : EnrichedFunctor V D C}
  {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))

include q in
theorem foldFunctor_isCofibrant (x : U (Collage F)) :
    IsCofibrant ((foldFunctor F).forget.obj x) := by
  obtain ⟨c | d, h⟩ := x
  · have : IsCofibrant (ForgetEnrichment.of V c) := h.1
    exact DerivedQuillenAdjunction.quillenLeft_isCofibrant q (ForgetEnrichment.of V c)
  · exact h.1

/-- The comparison of the homotopy category of the collage with the localization of the target. -/
@[expose] def collageToLocalization : (nerve (Collage F)).HomotopyCategory ⥤
    (weakEquivalences (U D)).Localization :=
  nerveToLocalization (foldFunctor F) hD (foldFunctor_isCofibrant q)

theorem targetInclusion_comp_foldFunctor :
    (targetInclusion F).comp V (foldFunctor F) = bifibrantInclusion D := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  simp

/-- The comparison `κ` of the homotopy category of `N(C°)` with the localization of `C` at the weak
equivalences, where the simplices of the nerve are lifted to a larger universe. -/
@[expose] def liftedNerveToLocalization (hC : IsSimplicialModelCategory.{u} (U C)) :
    ((SSet.uliftFunctor.{a, max u v}).obj (nerve (BifibrantCategory C))).HomotopyCategory ⥤
      (weakEquivalences (U C)).Localization :=
  homotopyCategoryULiftDown.{a} _ ⋙ bifibrantNerveToLocalization hC

instance : (liftedNerveToLocalization.{u, v, a} hC).IsEquivalence :=
  Functor.isEquivalence_trans _ _

/-- The left derived functor on a bifibrant object is computed by `F` itself. -/
def leftDerivedNerveIso : bifibrantNerveToLocalization hC ⋙ q.leftDerived ≅
    nerveToLocalization ((sourceInclusion F).comp V (foldFunctor F)) hD
      (fun x ↦ foldFunctor_isCofibrant q ((sourceInclusion F).forget.obj x)) :=
  Truncated.HomotopyCategory.mkNatIso
    (fun x ↦
      haveI : IsCofibrant (ForgetEnrichment.of V
        ((simplicialNerveVertexEquiv (U (BifibrantCategory C))) x).val) :=
          (simplicialNerveVertexEquiv (U (BifibrantCategory C)) x).property.1
      @asIso _ _ _ _ (q.leftComparison.app (ForgetEnrichment.of V
        ((simplicialNerveVertexEquiv (U (BifibrantCategory C))) x).val))
          (q.isIso_leftComparison _))
    fun x y e ↦ by
      let f := (bifibrantInclusion C).forget.map
        (homOfNerveEdge (Edge.ofTruncated (X := nerve (BifibrantCategory C)) e))
      have h₁ : (bifibrantNerveToLocalization hC).map
          (HomotopyCategory.homMk (Edge.ofTruncated e)) = (weakEquivalences (U C)).Q.map f :=
        nerveToLocalization_map_homMk _ _ _ _
      have h₂ := nerveToLocalization_map_homMk ((sourceInclusion F).comp V (foldFunctor F)) hD
        (fun x ↦ foldFunctor_isCofibrant q ((sourceInclusion F).forget.obj x))
        (Edge.ofTruncated (X := nerve (BifibrantCategory C)) e)
      refine (congrArg (fun k ↦ q.leftDerived.map k ≫ _) h₁).trans
        ((q.leftComparison.naturality f).trans (congrArg (_ ≫ ·) (Eq.trans ?_ h₂.symm)))
      exact congrArg (weakEquivalences (U D)).Q.map (Category.assoc (obj := V) _ _ _)

/-- On the source block, the comparison of the collage is the left derived functor. -/
def sourceBlockIso : liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
    mapHomotopyCategory (correspondence F).sourceInclusion ⋙ collageToLocalization q hD :=
  Functor.isoWhiskerLeft (homotopyCategoryULiftDown.{max u v w} _) (leftDerivedNerveIso q hC hD) ≪≫
    (nerveMapLocalizationIso.{u, v, w} hD (foldFunctor F) (sourceInclusion F) _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg mapHomotopyCategory
      (correspondence_sourceInclusion F).symm)) _

/-- On the target block, the comparison of the collage is the comparison of `N(D°)`. -/
def targetBlockIso :
    mapHomotopyCategory (correspondence F).targetInclusion ⋙ collageToLocalization q hD ≅
      liftedNerveToLocalization.{u, w, max u v w} hD :=
  Functor.isoWhiskerRight (eqToIso (congrArg mapHomotopyCategory
      (correspondence_targetInclusion F))) _ ≪≫
    nerveMapLocalizationIso.{u, w, v} hD (foldFunctor F) (targetInclusion F) _
      (fun x ↦ foldFunctor_isCofibrant q ((targetInclusion F).forget.obj x)) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso
      (nerveToLocalization_congr hD _ targetInclusion_comp_foldFunctor _))

/-- The object of `C` which is a given vertex of `N(C°)`. -/
@[expose] def nerveObject (x : (nerve (BifibrantCategory C)) _⦋0⦌) : U C :=
  (bifibrantInclusion C).forget.obj (simplicialNerveVertexEquiv (U (BifibrantCategory C)) x)

variable (F) in
/-- The object of `D` given by a vertex of the nerve of the collage: `F x` for an object `x` of `C`,
and `y` itself for an object `y` of `D`. -/
@[expose] def collageObject (a : (nerve (Collage F)) _⦋0⦌) : U D :=
  (foldFunctor F).forget.obj (simplicialNerveVertexEquiv (U (Collage F)) a)

variable (F) in
theorem collageObject_sourceInclusion
    (x : ((SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))) _⦋0⦌) :
    collageObject F ((correspondence F).sourceInclusion.app (op ⦋0⦌) x) =
      F.forget.obj (nerveObject x.down) := by
  rw [correspondence_sourceInclusion]
  rfl

variable (F) in
theorem collageObject_targetInclusion
    (y : ((SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))) _⦋0⦌) :
    collageObject F ((correspondence F).targetInclusion.app (op ⦋0⦌) y) = nerveObject y.down := by
  rw [correspondence_targetInclusion]
  rfl

/-- The morphism of `D` given by an edge of the nerve of the collage. An edge from an object `x` of
`C` to an object `y` of `D` is a morphism `F x ⟶ y`. -/
@[expose] def collageEdgeHom {a b : (nerve (Collage F)) _⦋0⦌} (e : Edge a b) {c d : U D}
    (ha : collageObject F a = c) (hb : collageObject F b = d) : c ⟶ d :=
  eqToHom ha.symm ≫ (foldFunctor F).forget.map (homOfNerveEdge (C := U (Collage F)) e) ≫ eqToHom hb

theorem sourceBlockIso_hom_app
    (x : ((SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))) _⦋0⦌) :
    (sourceBlockIso q hC hD).hom.app (HomotopyCategory.mk x) =
      q.leftComparison.app (nerveObject x.down) ≫
        (weakEquivalences (U D)).Q.map (eqToHom (collageObject_sourceInclusion F x).symm) := by
  refine congrArg (q.leftComparison.app (nerveObject x.down) ≫ ·) ?_
  refine (Category.id_comp _).trans ?_
  refine (congrArg (collageToLocalization q hD).map (eqToHom_app
    (congrArg mapHomotopyCategory (correspondence_sourceInclusion F).symm) _)).trans ?_
  rw [eqToHom_map, eqToHom_map]
  rfl

theorem targetBlockIso_hom_app
    (y : ((SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))) _⦋0⦌) :
    (targetBlockIso q hD).hom.app (HomotopyCategory.mk y) =
      (weakEquivalences (U D)).Q.map (eqToHom (collageObject_targetInclusion F y)) := by
  let H₀ := congrArg mapHomotopyCategory (correspondence_targetInclusion F)
  let a := Functor.isoWhiskerRight (eqToIso H₀) (collageToLocalization q hD)
  let b := nerveMapLocalizationIso.{u, w, v} hD (foldFunctor F) (targetInclusion F)
    (foldFunctor_isCofibrant q)
      (fun x ↦ foldFunctor_isCofibrant q ((targetInclusion F).forget.obj x))
  let H := nerveToLocalization_congr hD
    (fun x ↦ foldFunctor_isCofibrant q ((targetInclusion F).forget.obj x))
    (targetInclusion_comp_foldFunctor (F := F)) (fun x : U (BifibrantCategory D) ↦ x.property.1)
  let c := Functor.isoWhiskerLeft
    (homotopyCategoryULiftDown.{max u v w} (nerve (BifibrantCategory D))) (eqToIso H)
  have ha : a.hom.app (HomotopyCategory.mk y) = eqToHom (congrArg
      (weakEquivalences (U D)).Q.obj (collageObject_targetInclusion F y)) :=
    (congrArg (collageToLocalization q hD).map (eqToHom_app H₀ (HomotopyCategory.mk y))).trans
      (eqToHom_map _ _)
  have hb : b.hom.app (HomotopyCategory.mk y) = 𝟙 _ := rfl
  have hc : c.hom.app (HomotopyCategory.mk y) = 𝟙 _ :=
    eqToHom_app H (HomotopyCategory.mk y.down)
  have h : (targetBlockIso q hD).hom.app (HomotopyCategory.mk y) =
    a.hom.app (HomotopyCategory.mk y) ≫ b.hom.app (HomotopyCategory.mk y) ≫
      c.hom.app (HomotopyCategory.mk y) := rfl
  rw [h, hb, hc]
  refine (congrArg₂ (· ≫ ·) ha (Category.id_comp _)).trans ?_
  exact (Category.comp_id _).trans (eqToHom_map _ _).symm

/-- The comparison of the collage is bijective on mixed morphisms. -/
theorem collageToLocalization_bijective (x y) :
    Function.Bijective fun φ : (mapHomotopyCategory (correspondence F).sourceInclusion).obj x ⟶
      (mapHomotopyCategory (correspondence F).targetInclusion).obj y ↦
        (collageToLocalization q hD).map φ := by
  rw [correspondence_sourceInclusion, correspondence_targetInclusion]
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  exact nerveToLocalization_map_bijective_of_vertices (foldFunctor F) hD
    (foldFunctor_isCofibrant q) ((sourceMap F).app (op ⦋0⦌) x) ((targetMap F).app (op ⦋0⦌) y)
    (simplicialNerveVertexEquiv (U (BifibrantCategory D)) y.down).property.2
    (inferInstanceAs (IsIso (𝟙 _)))

/-- The value of the comparison of the collage on an edge from an object of `C` to one of `D`. -/
private theorem blockIso_comp (x) (y) (e : Edge ((correspondence F).sourceInclusion.app (op ⦋0⦌) x)
    ((correspondence F).targetInclusion.app (op ⦋0⦌) y)) :
    (sourceBlockIso q hC hD).hom.app (HomotopyCategory.mk x) ≫
        (collageToLocalization q hD).map (HomotopyCategory.homMk e) ≫
          (targetBlockIso q hD).hom.app (HomotopyCategory.mk y) =
      q.leftComparison.app (nerveObject x.down) ≫ (weakEquivalences (U D)).Q.map
        (collageEdgeHom e (collageObject_sourceInclusion F x)
          (collageObject_targetInclusion F y)) := by
  have h := nerveToLocalization_map_homMk (foldFunctor F) hD (foldFunctor_isCofibrant q) e
  refine (congrArg₂ (· ≫ ·) (sourceBlockIso_hom_app q hC hD x)
    (congrArg₂ (· ≫ ·) h (targetBlockIso_hom_app q hD y))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (q.leftComparison.app _ ≫ ·) ?_)
  exact (((weakEquivalences (U D)).Q.map_comp _ _).trans
    (congrArg (_ ≫ ·) ((weakEquivalences (U D)).Q.map_comp _ _))).symm

section Comparison

include q A hC hD

/-- The projection of the collage is an inner fibration, as part of HTT 5.2.4.6. -/
theorem correspondence_innerFibration : InnerFibration (correspondence F).projection :=
  (originalAdjunction q A hC hD).cartesian.innerFibration

theorem correspondence_total_quasicategory : (correspondence F).total.Quasicategory :=
  have := correspondence_innerFibration q A hC hD
  quasicategory_of_innerFibration (correspondence F).projection

variable {f : (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)) ⟶
    (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))}
  {g : (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D)) ⟶
    (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))}

omit q A hC hD in
/-- The morphism `F x ⟶ f x` of `D` given by the edge `x ⟶ f x` of a left associated functor. -/
@[expose] def leftCylinderHom (K : (correspondence F).Cylinder (correspondence F).sourceInclusion
    (f ≫ (correspondence F).targetInclusion))
    (x : ((SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))) _⦋0⦌) :
    F.forget.obj (nerveObject x.down) ⟶ nerveObject (f.app (op ⦋0⦌) x).down :=
  collageEdgeHom (K.edge x) (collageObject_sourceInclusion F x)
    (collageObject_targetInclusion F (f.app (op ⦋0⦌) x))

omit q A hC hD in
/-- The morphism `F (g y) ⟶ y` of `D` given by the edge `g y ⟶ y` of a right associated functor. -/
@[expose] def rightCylinderHom (J : (correspondence F).Cylinder
    (g ≫ (correspondence F).sourceInclusion) (correspondence F).targetInclusion)
    (y : ((SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))) _⦋0⦌) :
    F.forget.obj (nerveObject (g.app (op ⦋0⦌) y).down) ⟶ nerveObject y.down :=
  collageEdgeHom (J.edge y) (collageObject_sourceInclusion F (g.app (op ⦋0⦌) y))
    (collageObject_targetInclusion F y)

/-- **HTT Remark 5.2.4.7.** Let `f : N(C°) ⟶ N(D°)` and `g : N(D°) ⟶ N(C°)` be the functors
associated to the correspondence `N(M°)` of a simplicial Quillen adjunction `(F, G)`, by the
cylinders `K` and `J`. We compare the homotopy categories of the nerves with the localizations at
the weak equivalences by `κ = liftedNerveToLocalization`.

* `hf` is the total left derived functor of `F`, by the isomorphism `α`. At `x` it is the composite
  `LF x ⟶ F x ⟶ f x` of the canonical map with the morphism `leftCylinderHom K x`.
* `hg` is the total right derived functor of `G`, by the isomorphism `β`. At `y` it is the composite
  `g y ⟶ G y ⟶ RG y` of the transpose of `rightCylinderHom J y` with the canonical map.
* `α` and `β` carry the adjunction `hf ⊣ hg` which the adjunction of ∞-categories `f ⊣ g` induces,
  `IntervalCorrespondence.homotopyAdjunction K hK J hJ`, to the derived adjunction. -/
theorem exists_derivedFunctor_comparison
    (K : (correspondence F).Cylinder (correspondence F).sourceInclusion
      (f ≫ (correspondence F).targetInclusion))
    (hK : ∀ x, IsCocartesianEdge (correspondence F).projection
      (IntervalCorrespondence.intervalEdge x ≫ K.hom))
    (J : (correspondence F).Cylinder (g ≫ (correspondence F).sourceInclusion)
      (correspondence F).targetInclusion)
    (hJ : ∀ y, IsCartesianEdge (correspondence F).projection
      (IntervalCorrespondence.intervalEdge y ≫ J.hom)) :
    haveI := correspondence_innerFibration q A hC hD
    haveI := correspondence_total_quasicategory q A hC hD
    ∃ (α : liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
        mapHomotopyCategory f ⋙ liftedNerveToLocalization.{u, w, max u v w} hD)
      (β : mapHomotopyCategory g ⋙ liftedNerveToLocalization.{u, v, max u v w} hC ≅
        liftedNerveToLocalization.{u, w, max u v w} hD ⋙ q.rightDerived),
      (∀ x, α.hom.app (HomotopyCategory.mk x) = q.leftComparison.app (nerveObject x.down) ≫
        (weakEquivalences (U D)).Q.map (leftCylinderHom K x)) ∧
      (∀ y, β.hom.app (HomotopyCategory.mk y) =
        (weakEquivalences (U C)).Q.map (adj.homEquiv _ _ (rightCylinderHom J y)) ≫
          q.rightComparison.app (nerveObject y.down)) ∧
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        q.derivedAdjunction.homEquiv _ _
            (α.hom.app x ≫ (liftedNerveToLocalization.{u, w, max u v w} hD).map φ) =
          (liftedNerveToLocalization.{u, v, max u v w} hC).map
            ((IntervalCorrespondence.homotopyAdjunction K hK J hJ).homEquiv x y φ) ≫
              β.hom.app y := by
  have := correspondence_innerFibration q A hC hD
  have := correspondence_total_quasicategory q A hC hD
  obtain ⟨α, β, hα, hβ, h⟩ := IntervalCorrespondence.exists_homotopyCategory_comparison
    q.derivedAdjunction (sourceBlockIso q hC hD) (targetBlockIso q hD)
      (collageToLocalization_bijective q hD) K hK J hJ
  refine ⟨α, β, fun x ↦ (hα x).trans ?_, fun y ↦ (hβ y).trans ?_, h⟩
  · exact blockIso_comp q hC hD x _ (K.edge x)
  · refine (congrArg _ (blockIso_comp q hC hD _ y (J.edge y))).trans ?_
    exact q.derived_homEquiv _

/-- The adjunction `hf ⊣ hg` in `exists_derivedFunctor_comparison` is the one induced by the
adjunction of ∞-categories `f ⊣ g` of HTT Proposition 5.2.4.6: there is a unit transformation
`η : 𝟙 ⟶ f ≫ g`, in the sense of HTT Definition 5.2.2.7, whose components represent its unit. -/
theorem exists_isUnit_homotopyAdjunction
    (K : (correspondence F).Cylinder (correspondence F).sourceInclusion
      (f ≫ (correspondence F).targetInclusion))
    (hK : ∀ x, IsCocartesianEdge (correspondence F).projection
      (IntervalCorrespondence.intervalEdge x ≫ K.hom))
    (J : (correspondence F).Cylinder (g ≫ (correspondence F).sourceInclusion)
      (correspondence F).targetInclusion)
    (hJ : ∀ y, IsCartesianEdge (correspondence F).projection
      (IntervalCorrespondence.intervalEdge y ≫ J.hom)) :
    haveI := correspondence_innerFibration q A hC hD
    haveI := correspondence_total_quasicategory q A hC hD
    haveI := (originalAdjunction q A hC hD).sourceQuasicategory
    ∃ η : AdjunctionUnitTransformation f g, η.IsUnit ∧ ∀ x,
      (IntervalCorrespondence.homotopyAdjunction K hK J hJ).unit.app (HomotopyCategory.mk x) =
        HomotopyCategory.homMk (η.component x) := by
  have := correspondence_innerFibration q A hC hD
  have := correspondence_total_quasicategory q A hC hD
  have := (originalAdjunction q A hC hD).sourceQuasicategory
  have := (originalAdjunction q A hC hD).targetQuasicategory
  exact IntervalCorrespondence.exists_isUnit_homotopyAdjunction K hK J hJ
    (originalAdjunction q A hC hD).cartesian

/-- The left adjoint of HTT Remark 5.2.4.7 alone: `hf` is the total left derived functor. -/
theorem nonempty_leftDerivedIso (hf : (correspondence F).IsAssociatedLeft f) :
    Nonempty (liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
      mapHomotopyCategory f ⋙ liftedNerveToLocalization.{u, w, max u v w} hD) := by
  obtain ⟨_, _, -, hg⟩ := exists_originalDerivedTransitions q A hC hD
  obtain ⟨⟨K, hK⟩, ⟨J, hJ⟩⟩ := And.intro hf hg
  obtain ⟨α, -⟩ := exists_derivedFunctor_comparison q A hC hD K hK J hJ
  exact ⟨α⟩

/-- The right adjoint of HTT Remark 5.2.4.7 alone: `hg` is the total right derived functor. -/
theorem nonempty_rightDerivedIso (hg : (correspondence F).IsAssociatedRight g) :
    Nonempty (mapHomotopyCategory g ⋙ liftedNerveToLocalization.{u, v, max u v w} hC ≅
      liftedNerveToLocalization.{u, w, max u v w} hD ⋙ q.rightDerived) := by
  obtain ⟨_, _, hf, -⟩ := exists_originalDerivedTransitions q A hC hD
  obtain ⟨⟨K, hK⟩, ⟨J, hJ⟩⟩ := And.intro hf hg
  obtain ⟨-, β, -⟩ := exists_derivedFunctor_comparison q A hC hD K hK J hJ
  exact ⟨β⟩

end Comparison

section LiteralNerves

/-- Removing a universe lift within the same universe, on homotopy categories. -/
private def mapSimplifyInvIso (X : SSet.{a}) :
    mapHomotopyCategory (simplifyNerveLift X).inv ⋙ homotopyCategoryULiftDown.{a} X ≅ 𝟭 _ :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun _ _ e ↦
    (Category.comp_id _).trans (Eq.trans
      (homotopyCategoryULiftDown_map X
        ((Edge.ofTruncated (X := X) e).map (simplifyNerveLift X).inv)) (Category.id_comp _).symm)

variable {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] {F : EnrichedFunctor V C D}
  {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))

theorem collageObject_sourceInclusion_onNerves (x : (nerve (BifibrantCategory C)) _⦋0⦌) :
    collageObject F ((originalAdjunctionOnNerves q A hC hD).sourceInclusion.app (op ⦋0⦌) x) =
      F.forget.obj (nerveObject x) :=
  (congrArg (fun k ↦ collageObject F (k.app (op ⦋0⦌) x)) (Category.assoc
    (simplifyNerveLift (nerve (BifibrantCategory C))).inv (correspondence F).source _)).trans
      (collageObject_sourceInclusion F
        ((simplifyNerveLift (nerve (BifibrantCategory C))).inv.app (op ⦋0⦌) x))

theorem collageObject_targetInclusion_onNerves (y : (nerve (BifibrantCategory D)) _⦋0⦌) :
    collageObject F ((originalAdjunctionOnNerves q A hC hD).targetInclusion.app (op ⦋0⦌) y) =
      nerveObject y :=
  (congrArg (fun k ↦ collageObject F (k.app (op ⦋0⦌) y)) (Category.assoc
    (simplifyNerveLift (nerve (BifibrantCategory D))).inv (correspondence F).target _)).trans
      (collageObject_targetInclusion F
        ((simplifyNerveLift (nerve (BifibrantCategory D))).inv.app (op ⦋0⦌) y))

variable {q A hC hD}
  {f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory D)}
  {g : nerve (BifibrantCategory D) ⟶ nerve (BifibrantCategory C)}

/-- The morphism `F x ⟶ f x` of `D` given by the edge `x ⟶ f x` of a left associated functor. -/
@[expose] def leftCylinderHomOnNerves (K : (originalAdjunctionOnNerves q A hC hD).Cylinder
    (originalAdjunctionOnNerves q A hC hD).sourceInclusion
    (f ≫ (originalAdjunctionOnNerves q A hC hD).targetInclusion))
    (x : (nerve (BifibrantCategory C)) _⦋0⦌) :
    F.forget.obj (nerveObject x) ⟶ nerveObject (f.app (op ⦋0⦌) x) :=
  collageEdgeHom (K.edge x) (collageObject_sourceInclusion_onNerves q A hC hD x)
    (collageObject_targetInclusion_onNerves q A hC hD (f.app (op ⦋0⦌) x))

/-- The morphism `F (g y) ⟶ y` of `D` given by the edge `g y ⟶ y` of a right associated functor. -/
@[expose] def rightCylinderHomOnNerves (J : (originalAdjunctionOnNerves q A hC hD).Cylinder
    (g ≫ (originalAdjunctionOnNerves q A hC hD).sourceInclusion)
    (originalAdjunctionOnNerves q A hC hD).targetInclusion)
    (y : (nerve (BifibrantCategory D)) _⦋0⦌) :
    F.forget.obj (nerveObject (g.app (op ⦋0⦌) y)) ⟶ nerveObject y :=
  collageEdgeHom (J.edge y) (collageObject_sourceInclusion_onNerves q A hC hD (g.app (op ⦋0⦌) y))
    (collageObject_targetInclusion_onNerves q A hC hD y)

variable (q A hC hD)

instance : IsIso (originalAdjunctionOnNerves q A hC hD).source :=
  inferInstanceAs (IsIso ((simplifyNerveLift (nerve (BifibrantCategory C))).inv ≫
    (correspondence F).source))

instance : IsIso (originalAdjunctionOnNerves q A hC hD).target :=
  inferInstanceAs (IsIso ((simplifyNerveLift (nerve (BifibrantCategory D))).inv ≫
    (correspondence F).target))

/-- **HTT Remark 5.2.4.7 on the nerves themselves.** If the objects of `C` and `D` lie in one
universe, the functors `f` and `g` of the adjunction of HTT Proposition 5.2.4.6 are maps between
`N(C°)` and `N(D°)`, and the statement of `exists_derivedFunctor_comparison` holds without a
universe lift. -/
theorem exists_derivedFunctor_comparison_onNerves
    (K : (originalAdjunctionOnNerves q A hC hD).Cylinder
      (originalAdjunctionOnNerves q A hC hD).sourceInclusion
      (f ≫ (originalAdjunctionOnNerves q A hC hD).targetInclusion))
    (hK : ∀ x, IsCocartesianEdge (originalAdjunctionOnNerves q A hC hD).projection
      (IntervalCorrespondence.intervalEdge x ≫ K.hom))
    (J : (originalAdjunctionOnNerves q A hC hD).Cylinder
      (g ≫ (originalAdjunctionOnNerves q A hC hD).sourceInclusion)
      (originalAdjunctionOnNerves q A hC hD).targetInclusion)
    (hJ : ∀ y, IsCartesianEdge (originalAdjunctionOnNerves q A hC hD).projection
      (IntervalCorrespondence.intervalEdge y ≫ J.hom)) :
    haveI : InnerFibration (originalAdjunctionOnNerves q A hC hD).projection :=
      correspondence_innerFibration q A hC hD
    haveI : (originalAdjunctionOnNerves q A hC hD).total.Quasicategory :=
      correspondence_total_quasicategory q A hC hD
    ∃ (α : bifibrantNerveToLocalization hC ⋙ q.leftDerived ≅
        mapHomotopyCategory f ⋙ bifibrantNerveToLocalization hD)
      (β : mapHomotopyCategory g ⋙ bifibrantNerveToLocalization hC ≅
        bifibrantNerveToLocalization hD ⋙ q.rightDerived),
      (∀ x, α.hom.app (HomotopyCategory.mk x) = q.leftComparison.app (nerveObject x) ≫
        (weakEquivalences (U D)).Q.map (leftCylinderHomOnNerves K x)) ∧
      (∀ y, β.hom.app (HomotopyCategory.mk y) =
        (weakEquivalences (U C)).Q.map (adj.homEquiv _ _ (rightCylinderHomOnNerves J y)) ≫
          q.rightComparison.app (nerveObject y)) ∧
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        q.derivedAdjunction.homEquiv _ _
            (α.hom.app x ≫ (bifibrantNerveToLocalization hD).map φ) =
          (bifibrantNerveToLocalization hC).map
            ((IntervalCorrespondence.homotopyAdjunction K hK J hJ).homEquiv x y φ) ≫
              β.hom.app y := by
  let N := (originalAdjunctionOnNerves q A hC hD).toIntervalCorrespondence
  let e := simplifyNerveLift (nerve (BifibrantCategory C))
  let d := simplifyNerveLift (nerve (BifibrantCategory D))
  have : InnerFibration N.projection := correspondence_innerFibration q A hC hD
  have : N.total.Quasicategory := correspondence_total_quasicategory q A hC hD
  have hs : N.sourceInclusion = e.inv ≫ (correspondence F).sourceInclusion := Category.assoc _ _ _
  have ht : N.targetInclusion = d.inv ≫ (correspondence F).targetInclusion := Category.assoc _ _ _
  let s : mapHomotopyCategory N.sourceInclusion ≅
      mapHomotopyCategory e.inv ⋙ mapHomotopyCategory (correspondence F).sourceInclusion :=
    eqToIso (congrArg mapHomotopyCategory hs) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let t : mapHomotopyCategory N.targetInclusion ≅
      mapHomotopyCategory d.inv ⋙ mapHomotopyCategory (correspondence F).targetInclusion :=
    eqToIso (congrArg mapHomotopyCategory ht) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let σ : bifibrantNerveToLocalization hC ⋙ q.leftDerived ≅
      mapHomotopyCategory N.sourceInclusion ⋙ collageToLocalization q hD :=
    Functor.isoWhiskerRight (mapSimplifyInvIso _).symm
      (bifibrantNerveToLocalization hC ⋙ q.leftDerived) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory e.inv) (sourceBlockIso q hC hD) ≪≫
          Functor.isoWhiskerRight s.symm (collageToLocalization q hD)
  let τ : mapHomotopyCategory N.targetInclusion ⋙ collageToLocalization q hD ≅
      bifibrantNerveToLocalization hD :=
    Functor.isoWhiskerRight t (collageToLocalization q hD) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory d.inv) (targetBlockIso q hD) ≪≫
        Functor.isoWhiskerRight (mapSimplifyInvIso _) (bifibrantNerveToLocalization hD)
  have hσ (x : (nerve (BifibrantCategory C)) _⦋0⦌) : σ.hom.app (HomotopyCategory.mk x) =
      q.leftComparison.app (nerveObject x) ≫ (weakEquivalences (U D)).Q.map
        (eqToHom (collageObject_sourceInclusion_onNerves q A hC hD x).symm) := by
    let H := congrArg mapHomotopyCategory hs
    let x' := e.inv.app (op ⦋0⦌) x
    have h₁ : (collageToLocalization q hD).map (s.inv.app (HomotopyCategory.mk x)) =
        eqToHom (congrArg (fun T ↦ (weakEquivalences (U D)).Q.obj (collageObject F
          (T.app (op ⦋0⦌) x))) hs.symm) :=
      (congrArg (collageToLocalization q hD).map ((Category.id_comp _).trans
        (eqToHom_app H.symm (HomotopyCategory.mk x)))).trans (eqToHom_map _ _)
    have h₂ : (bifibrantNerveToLocalization hC ⋙ q.leftDerived).map
        ((mapSimplifyInvIso (nerve (BifibrantCategory C))).inv.app (HomotopyCategory.mk x)) =
          𝟙 _ := (bifibrantNerveToLocalization hC ⋙ q.leftDerived).map_id _
    refine (congrArg₂ (· ≫ ·) h₂ (congrArg₂ (· ≫ ·) (sourceBlockIso_hom_app q hC hD x')
      h₁)).trans ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
        (congrArg (q.leftComparison.app _ ≫ ·) ?_)))
    refine (congrArg (· ≫ _) (eqToHom_map _ _)).trans ((eqToHom_trans _ _).trans ?_)
    exact (eqToHom_map _ _).symm
  have hτ (y : (nerve (BifibrantCategory D)) _⦋0⦌) : τ.hom.app (HomotopyCategory.mk y) =
      (weakEquivalences (U D)).Q.map
        (eqToHom (collageObject_targetInclusion_onNerves q A hC hD y)) := by
    let H := congrArg mapHomotopyCategory ht
    let y' := d.inv.app (op ⦋0⦌) y
    have h₁ : (collageToLocalization q hD).map (t.hom.app (HomotopyCategory.mk y)) =
        eqToHom (congrArg (fun T ↦ (weakEquivalences (U D)).Q.obj (collageObject F
          (T.app (op ⦋0⦌) y))) ht) :=
      (congrArg (collageToLocalization q hD).map ((Category.comp_id _).trans
        (eqToHom_app H (HomotopyCategory.mk y)))).trans (eqToHom_map _ _)
    have h₂ : (bifibrantNerveToLocalization hD).map
        ((mapSimplifyInvIso (nerve (BifibrantCategory D))).hom.app (HomotopyCategory.mk y)) =
          𝟙 _ := (bifibrantNerveToLocalization hD).map_id _
    refine (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) (targetBlockIso_hom_app q hD y')
      h₂)).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_)
    refine (congrArg (_ ≫ ·) (eqToHom_map _ _)).trans ((eqToHom_trans _ _).trans ?_)
    exact (eqToHom_map _ _).symm
  have key (x) (y) (w : Edge (N.sourceInclusion.app (op ⦋0⦌) x)
      (N.targetInclusion.app (op ⦋0⦌) y)) :
      σ.hom.app (HomotopyCategory.mk x) ≫
        (collageToLocalization q hD).map (HomotopyCategory.homMk w) ≫
          τ.hom.app (HomotopyCategory.mk y) =
      q.leftComparison.app (nerveObject x) ≫ (weakEquivalences (U D)).Q.map
        (collageEdgeHom w (collageObject_sourceInclusion_onNerves q A hC hD x)
          (collageObject_targetInclusion_onNerves q A hC hD y)) := by
    refine (congrArg₂ (· ≫ ·) (hσ x) (congrArg₂ (· ≫ ·) (nerveToLocalization_map_homMk
      (foldFunctor F) hD (foldFunctor_isCofibrant q) w) (hτ y))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (q.leftComparison.app _ ≫ ·) ?_)
    exact (((weakEquivalences (U D)).Q.map_comp _ _).trans
      (congrArg (_ ≫ ·) ((weakEquivalences (U D)).Q.map_comp _ _))).symm
  have hΨ (x y) : Function.Bijective fun φ : (mapHomotopyCategory N.sourceInclusion).obj x ⟶
      (mapHomotopyCategory N.targetInclusion).obj y ↦ (collageToLocalization q hD).map φ := by
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    exact collageToLocalization_bijective q hD (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) x))
      (HomotopyCategory.mk (d.inv.app (op ⦋0⦌) y))
  obtain ⟨α, β, hα, hβ, h⟩ := IntervalCorrespondence.exists_homotopyCategory_comparison (M := N)
    q.derivedAdjunction σ τ hΨ K hK J hJ
  refine ⟨α, β, fun x ↦ (hα x).trans (key x _ (K.edge x)), fun y ↦ (hβ y).trans ?_, h⟩
  exact (congrArg _ (key _ y (J.edge y))).trans (q.derived_homEquiv _)

end LiteralNerves

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
