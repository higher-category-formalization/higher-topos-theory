module

public import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import all HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves

/-!
# Strict colimit cocones through a projective replacement

The ordinary-index case of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275)
(April 9, 2017, printed p. 257) for a diagram which need not be projectively cofibrant.

Let `A` be a simplicial model category and `F : I ⥤ A` an ordinary diagram of bifibrant
objects, with a cocone `c` whose apex is bifibrant. Suppose that `α : F' ⟶ F` is an objectwise
weak equivalence from a projectively cofibrant diagram of cofibrant objects, and that the
comparison from the ordinary colimit of `F'` to `c.pt` is a weak equivalence. Then the coherent
nerve of `c` is a colimit diagram in the nerve of the bifibrant objects
(`DiscreteIndex.isColimitDiagram_of_projectiveReplacement`).

The proof is that of `DiscreteIndex.isColimitDiagram_of_projectiveColimit`. Only the mapping
cone into each fibrant object changes. Precomposition with each component of `α` is a weak
equivalence of mapping complexes (the contravariant mapping complex is right Quillen on the
opposite model category), so an injectively fibrant replacement of the mapping diagram of `F'`
is also one of the mapping diagram of `F`, with the same comparison map.

The module imports two modules with `import all`. It uses their private identification of the
raised Hom presheaf of a bifibrant cocone with the ordinary contravariant Hom diagram, which is
not exposed publicly.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace DiscreteIndex

attribute [local instance] kanQuillenModelCategory

variable {I : Type u} [SmallCategory I] {A : Type (u+1)} [Category.{u} A]
  [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]

omit [EnrichedOrdinaryCategory SSet.{u} A] in
private theorem isFibrant_op' (X : A) [IsCofibrant X] : IsFibrant (op X) :=
  (isFibrant_iff_of_isTerminal (initial.to X).op initialIsInitial.op).2
    ((fibration_iff _).2 ((cofibration_iff (initial.to X)).1 inferInstance))

/-- Precomposition with an objectwise weak equivalence between diagrams of cofibrant objects
preserves the homotopy-limit property of the contravariant mapping cone into a fibrant object.
-/
private theorem isHomotopyLimit_contravariantHom_of_precompose
    (hA : IsSimplicialModelCategory.{u} A) {F F' : I ⥤ A} (α : F' ⟶ F)
    (hF : ∀ j, IsCofibrant (F.obj j)) (hF' : ∀ j, IsCofibrant (F'.obj j))
    (hα : ∀ j, WeakEquivalence (α.app j)) (c : Cocone F) (W : A) [IsFibrant W]
    (h : IsHomotopyLimit (((eHomFunctor SSet.{u} A).flip.obj W).mapCone
      ((Cocone.precompose α).obj c).op)) :
    IsHomotopyLimit (((eHomFunctor SSet.{u} A).flip.obj W).mapCone c.op) := by
  obtain ⟨T, hT⟩ := hA
  let Φ := (eHomFunctor SSet.{u} A).flip.obj W
  have hQ := T.isQuillenAdjunction_oppositeCotensor W hT
  obtain ⟨R', hR'⟩ := h
  have hmap (j : Iᵒᵖ) : WeakEquivalence (Φ.map (α.app j.unop).op) := by
    let : IsCofibrant (F.obj j.unop) := hF j.unop
    let : IsCofibrant (F'.obj j.unop) := hF' j.unop
    let : IsFibrant (op (F.obj j.unop)) := isFibrant_op' _
    let : IsFibrant (op (F'.obj j.unop)) := isFibrant_op' _
    let : WeakEquivalence (α.app j.unop).op :=
      (weakEquivalence_iff _).2 ((weakEquivalence_iff (α.app j.unop)).1 (hα j.unop))
    exact hQ.map_fibrant_weakEquivalence (α.app j.unop).op
  let R : InjectiveFibrantReplacement (F.op ⋙ Φ) :=
    { diagram := R'.diagram
      hom := Functor.whiskerRight (NatTrans.op α) Φ ≫ R'.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun j ↦ by
        have := (diagramWeakEquivalences_iff R'.hom).1 R'.weakEquivalence j
        have := hmap j
        change WeakEquivalence (Φ.map (α.app j.unop).op ≫ R'.hom.app j)
        infer_instance
      fibrant := R'.fibrant }
  have heq : R.comparison (Φ.mapCone c.op) =
      R'.comparison (Φ.mapCone ((Cocone.precompose α).obj c).op) := by
    apply limit.hom_ext
    intro j
    refine (limit.lift_π ((Cone.postcompose R.hom).obj (Φ.mapCone c.op)) j).trans
      (Eq.trans ?_ (limit.lift_π ((Cone.postcompose R'.hom).obj
        (Φ.mapCone ((Cocone.precompose α).obj c).op)) j).symm)
    change Φ.map (c.ι.app j.unop).op ≫ Φ.map (α.app j.unop).op ≫ R'.hom.app j =
      Φ.map (α.app j.unop ≫ c.ι.app j.unop).op ≫ R'.hom.app j
    rw [op_comp, Φ.map_comp, Category.assoc]
  exact ⟨R, heq ▸ hR'⟩

variable {F : I ⥤ A} (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j))
  (c : Cocone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt)

/-- The raised Hom family of a strict cocone passes the homotopy limit test as soon as a
projective replacement of its diagram has a weakly equivalent colimit. -/
private theorem isHomotopyLimit_ordinaryHomCone_of_projectiveReplacement
    [ModelCategory (I ⥤ A)] [HasColimitsOfShape I A] (hA : IsSimplicialModelCategory.{u} A)
    (hFib : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    {F' : I ⥤ A} [IsCofibrant F'] (hF' : ∀ j, IsCofibrant (F'.obj j)) (α : F' ⟶ F)
    (hα : ∀ j, WeakEquivalence (α.app j))
    [WeakEquivalence (colimit.desc F' ((Cocone.precompose α).obj c))]
    (Z : ForgetEnrichment SSet.{u+1} (bifibrantSimplicialCategory.{u,u+1,u,0} A)) :
    IsHomotopyLimit (ordinaryCone.{u,u+1}
      ((bifibrantCocone (pointwiseBifibrantCocone h c hc)).homStrictCone Z)) := by
  let W : BifibrantObject A := (show ULift.{u} (BifibrantObject A) from Z).down
  let : IsFibrant W.obj := W.property.2
  let : IsCofibrant c.pt := hc.1
  let : IsCofibrant ((Cocone.precompose α).obj c).pt := hc.1
  have hm' := isHomotopyLimit_contravariantHom_of_projectiveColimit hA hFib hW
    ((Cocone.precompose α).obj c) W.obj
  have hm := isHomotopyLimit_contravariantHom_of_precompose hA α (fun j ↦ (h j).1) hF' hα c
    W.obj hm'
  refine InjectiveLift.homotopyLimit hm (homIso h W) _ (Iso.refl _) ?_
  intro j
  rw [Iso.refl_hom, Category.id_comp]
  exact (Category.comp_id _).trans (homLeg h W c hc j)

/-- **HTT Theorem 4.2.4.1, ordinary index, through a projective replacement.** If an objectwise
weak equivalence `α : F' ⟶ F` from a projectively cofibrant diagram of cofibrant objects has a
colimit comparison `colim F' ⟶ c.pt` which is a weak equivalence, then the coherent nerve of
the supplied strict cocone `c` on `F` is a colimit diagram. The cocone `c` itself is not
replaced. -/
public theorem isColimitDiagram_of_projectiveReplacement [ModelCategory (I ⥤ A)]
    [HasColimitsOfShape I A] (hA : IsSimplicialModelCategory.{u} A)
    (hFib : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    {F' : I ⥤ A} [IsCofibrant F'] (hF' : ∀ j, IsCofibrant (F'.obj j)) (α : F' ⟶ F)
    (hα : ∀ j, WeakEquivalence (α.app j))
    [WeakEquivalence (colimit.desc F' ((Cocone.precompose α).obj c))] :
    IsColimitDiagram (bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)) := by
  apply (isColimitDiagram_bifibrantCoconeNerve_iff hA _).2
  intro Z
  let := hasTerminal_nativePresheaves (raisedIndex.{u,u+1} I)
  exact nativeComparison_of_isHomotopyLimit.{u,u+1} _
    (isHomotopyLimit_ordinaryHomCone_of_projectiveReplacement h c hc hA hFib hW hF' α hα Z)

end DiscreteIndex

end

end HigherToposTheory
