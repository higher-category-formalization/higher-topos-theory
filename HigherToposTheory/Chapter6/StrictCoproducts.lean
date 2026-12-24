module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.StrictKanProductCones
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Strict coproducts in coherent nerves

Let `B` be a simplicial category whose Hom complexes are Kan complexes. A family of arrows
`x a ⟶ s` of `B` gives a coproduct diagram in the coherent nerve of `B` if for every `z` the map of
Kan complexes from `Hom(s, z)` to the product of the `Hom(x a, z)` is a homotopy equivalence
(`exists_coproduct_simplicialNerve`).

This is one direction of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for coproducts. The
proof passes to the opposite simplicial category and detects the product by the corepresentable
functors.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem unit_whisker_braiding {A E C : SSet.{u}} (g : 𝟙_ SSet.{u} ⟶ E) (c : E ⊗ A ⟶ C) :
    (ρ_ A).inv ≫ A ◁ g ≫ (β_ A E).hom ≫ c = (λ_ A).inv ≫ g ▷ A ≫ c := by
  have h : (ρ_ A).inv ≫ (β_ A (𝟙_ SSet.{u})).hom = (λ_ A).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_leftUnitor]
  rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% h]

variable {B : SmallSimplicialCategory.{u}}

private theorem eHomWhiskerLeft_opposite {x y : ForgetEnrichment SSet.{u} B} (f : x ⟶ y)
    (z : ForgetEnrichment SSet.{u} B) :
    eHomWhiskerLeft SSet.{u} (show ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B) from op z)
        ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B).map f.op) =
      eHomWhiskerRight SSet.{u} f z := by
  exact unit_whisker_braiding (eHomEquiv SSet.{u} f) (eComp SSet.{u} x y z)

private theorem weakEquivalence_congr {A : Type u} {P : SSet.{u}} {Q : A → SSet.{u}}
    {f g : ∀ a, P ⟶ Q a} (h : ∀ a, f a = g a)
    (hg : simplicialGeometricWeakEquivalences (Pi.lift g)) :
    simplicialGeometricWeakEquivalences (Pi.lift f) := by
  obtain rfl : f = g := funext h
  exact hg

/-- **Strict products.** A family of arrows `s ⟶ x a` of a simplicial category gives a product
diagram in the coherent nerve if for every `z` the map `Hom(z, s) ⟶ ∏ Hom(z, x a)` is a homotopy
equivalence. -/
private theorem exists_product_simplicialNerve (hKan : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    {A : Type u} {x : A → ForgetEnrichment SSet.{u} B} {s : ForgetEnrichment SSet.{u} B}
    (i : ∀ a, s ⟶ x a)
    (h : ∀ z : ForgetEnrichment SSet.{u} B, simplicialGeometricWeakEquivalences
      (Pi.lift fun a ↦ eHomWhiskerLeft SSet.{u} z (i a))) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ simplicialNerveFunctor.obj B,
      IsLimitDiagram q ∧ simplicialLeftConeDiagram.app _ ≫ q =
        nerveMap (Discrete.functor x) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B) := by
  let t : Cone (Discrete.functor x) := Fan.mk s i
  refine ⟨nerveLeftCone t ≫ nerveMap (𝟭 (ForgetEnrichment SSet.{u} B)) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B), ?_, ?_⟩
  · refine isLimitDiagram_strictCoherentCone_of_strictKanCone hKan _ _ fun z ↦ ?_
    let F := enrichedDiagramHomFunctor B (𝟭 (ForgetEnrichment SSet.{u} B)) z
    let P : Cone (Discrete.functor x ⋙ F) :=
      { pt := ∏ᶜ fun a ↦ (z ⟶[SSet.{u}] x a)
        π := Discrete.natTrans fun a ↦ Pi.π (fun a ↦ (z ⟶[SSet.{u}] x a)) a.as }
    let hP : IsLimit P :=
      { lift := fun c ↦ Pi.lift fun a ↦ c.π.app ⟨a⟩
        fac := fun c a ↦ Pi.lift_comp_π _ _
        uniq := fun c m hm ↦ Pi.hom_ext _ _ fun a ↦ (hm ⟨a⟩).trans
          (Pi.lift_comp_π (fun a ↦ c.π.app ⟨a⟩) a).symm }
    exact (isLimitDiagram_strictKanCone_discrete_iff t F _ hP).2 (h z)
  · rw [← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone]
    rfl

private theorem discreteNerveOpIso_inv_discreteVertex {A : Type u} (a : A) :
    (discreteNerveOpIso A).inv.app (op ⦋0⦌) (discreteVertex a) =
      opObjEquiv.symm (discreteVertex a) := by
  let X (a : A) : (nerve (Discrete A)) _⦋0⦌ := discreteVertex a
  have hX (v : (nerve (Discrete A)) _⦋0⦌) : (discreteDiagram X).app (op ⦋0⦌) v = v := by
    have hv : v = discreteVertex (v.obj 0).as := ComposableArrows.ext₀ rfl
    rw [hv]
    exact discreteDiagram_app_zero X _
  have h := ConcreteCategory.congr_hom (congr_app
    (discreteNerveOpIso_inv_comp_op_discreteDiagram X) (op ⦋0⦌)) (discreteVertex a)
  refine opObjEquiv.injective ?_
  refine (hX _).symm.trans ((congrArg opObjEquiv h).trans ?_)
  exact congrArg opObjEquiv (discreteDiagram_app_zero (fun a ↦ opObjEquiv.symm (X a)) a)

/-- A product diagram in `Cᵒᵖ` gives a coproduct diagram in `C`. -/
private theorem exists_coproduct_of_op {C : SSet.{u}} [C.Quasicategory] {A : Type u}
    (p : simplicialLeftCone (nerve (Discrete A)) ⟶ C.op) (hp : IsLimitDiagram p) :
    ∃ q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C, IsCoproductDiagram q ∧
      ∀ a, (simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) = opObjEquiv
        ((simplicialLeftConeDiagram.app _ ≫ p).app (op ⦋0⦌) (discreteVertex a)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  let o : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  have hq := (isLimitDiagram_iff_isColimitDiagram_opposite p).1 hp
  let k : nerve (Discrete A) ≅ (nerve (Discrete A)).op := (discreteNerveOpIso A).symm
  refine ⟨simplicialJoinBifunctor.map (k.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    oppositeLimitConeDiagram p ≫ o.hom, (isColimitDiagram_iff_of_iso k _).1
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (MorphismProperty.of_isIso _ o.hom) _).2 hq), fun a ↦ ?_⟩
  have h : simplicialJoinInl (nerve (Discrete A)) (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (k.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram p ≫ o.hom =
      k.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app _ ≫ p) ≫ o.hom := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    refine congrArg (k.hom ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ o.hom) ?_))
    exact (simplicialLeftConeOpIso_inv_diagram_assoc _ (opFunctor.map p)).trans
      (opFunctor.map_comp _ _).symm
  rw [h]
  exact congrArg (fun v ↦ opObjEquiv ((opFunctor.map (simplicialLeftConeDiagram.app _ ≫ p)).app
    (op ⦋0⦌) v)) (discreteNerveOpIso_inv_discreteVertex a)

/-- **Strict coproducts.** Let `B` be a simplicial category whose Homs are Kan complexes. Arrows
`i a : x a ⟶ s` of `B` give a coproduct diagram in the coherent nerve of `B` if for every `z` the
map `Hom(s, z) ⟶ ∏ Hom(x a, z)` is a homotopy equivalence. -/
theorem exists_coproduct_simplicialNerve (hKan : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    {A : Type u} {x : A → ForgetEnrichment SSet.{u} B} {s : ForgetEnrichment SSet.{u} B}
    (i : ∀ a, x a ⟶ s)
    (h : ∀ z : ForgetEnrichment SSet.{u} B, simplicialGeometricWeakEquivalences
      (Pi.lift fun a ↦ eHomWhiskerRight SSet.{u} (i a) z)) :
    ∃ q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B,
      IsCoproductDiagram q ∧ ∀ a, coherentNerveVertexEquiv B
        ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) = x a := by
  let N := simplicialNerveFunctor.obj B
  have : N.Quasicategory := @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _ hKan
  have hKan' (x y : NativeCoherentOpposite.O B) : (x ⟶[SSet.{u}] y).KanComplex :=
    hKan y.unop x.unop
  let N' := simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)
  have : N'.Quasicategory := @SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B)) _ _ hKan'
  have : N.op.Quasicategory := quasicategory_op
  have : N.op.op.Quasicategory := quasicategory_op
  let e : N.op ≅ N' := simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)
  obtain ⟨p, hp, hpx⟩ := exists_product_simplicialNerve hKan'
    (fun a ↦ (forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B).map (i a).op) (fun z ↦ by
      have h' := h z.unop
      exact weakEquivalence_congr (fun a ↦ eHomWhiskerLeft_opposite (i a) z.unop) h')
  have hp' : IsLimitDiagram (p ≫ e.inv) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (MorphismProperty.of_isIso _ e.inv) p).2 hp
  obtain ⟨q, hq, hqx⟩ := exists_coproduct_of_op _ hp'
  refine ⟨q, hq, fun a ↦ ?_⟩
  have h₁ : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ p ≫ e.inv = _ ≫ e.inv :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) hpx)
  refine (congrArg (coherentNerveVertexEquiv B) ((hqx a).trans (congrArg
    (fun f ↦ opObjEquiv (f.app (op ⦋0⦌) (discreteVertex a))) h₁))).trans ?_
  exact (coherentNerveVertexEquiv_eval _).trans rfl

end

end HigherToposTheory
