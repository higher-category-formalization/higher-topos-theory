module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import HigherToposTheory.Chapter1.HomotopyLimitFinalDiagram
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Final

/-!
# Homotopy right Kan extension along the interval projection

The first coordinate of the interval poset is contravariant, so the diagram
being extended has source the opposite poset. See HTT Lemma A.3.6.14,
April 2017, printed p. 902 ([PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920)).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.IntervalProjection

universe u w z

variable (P : Type u) [PartialOrder P]

/-- The poset of intervals, with the upper endpoint contravariant. -/
abbrev Intervals := {p : Pᵒᵈ × P // p.2 ≤ OrderDual.ofDual p.1}

/-- The first projection of the original interval poset. -/
@[expose] def projection : Intervals P ⥤ Pᵒᵖ :=
  (show Monotone (fun p : Intervals P => p.1.1) from fun _ _ h => h.1).functor ⋙
    (orderDualEquivalence P).functor

variable {P}

private def fiberInclusion (a : P) : Set.Iic a ⥤ Intervals P :=
  (show Monotone (fun b : Set.Iic a => (⟨(OrderDual.toDual a, b.1), b.2⟩ : Intervals P))
    from fun _ _ h => ⟨le_rfl, h⟩).functor

/-- The inclusion of the fixed-first-coordinate fiber into the original comma category. -/
def fiberToComma (a : P) : Set.Iic a ⥤ StructuredArrow (Opposite.op a) (projection P) where
  obj b := StructuredArrow.mk (Y := (fiberInclusion a).obj b) (𝟙 _)
  map f := StructuredArrow.homMk ((fiberInclusion a).map f) (Subsingleton.elim _ _)

private theorem commaBound {a : P} (x : StructuredArrow (Opposite.op a) (projection P)) :
    OrderDual.ofDual x.right.1.1 ≤ a :=
  leOfHom x.hom.unop

private def commaToFiber (a : P) : StructuredArrow (Opposite.op a) (projection P) ⥤ Set.Iic a where
  obj x := ⟨x.right.1.2, x.right.2.trans (commaBound x)⟩
  map f := homOfLE (leOfHom f.right).2

private def fiberCommaAdjunction (a : P) : fiberToComma a ⊣ commaToFiber a :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ x =>
      { toFun := fun f => homOfLE (leOfHom f.right).2
        invFun := fun f => StructuredArrow.homMk
          (homOfLE ⟨commaBound x, leOfHom f⟩) (Subsingleton.elim _ _)
        left_inv := fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
        right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
    homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- The original comma category has the fixed-upper-endpoint fiber as a
coinitial subcategory. Its inclusion keeps the second coordinate. -/
theorem fiberToComma_initial (a : P) : (fiberToComma a).Initial := by
  let : (fiberToComma a).IsLeftAdjoint := ⟨_, ⟨fiberCommaAdjunction a⟩⟩
  infer_instance

private def lowerFiberPoint {a : P} (x : Intervals P) (h : OrderDual.ofDual x.1.1 ≤ a) : Set.Iic a :=
  ⟨x.1.2, x.2.trans h⟩

private def fiberOverPoint {a : P} (x : Intervals P) (h : OrderDual.ofDual x.1.1 ≤ a) :
    CostructuredArrow (fiberInclusion a) x :=
  CostructuredArrow.mk (Y := lowerFiberPoint x h) (homOfLE ⟨h, le_rfl⟩)

private def fiberOverPointTerminal {a : P} (x : Intervals P) (h : OrderDual.ofDual x.1.1 ≤ a) :
    IsTerminal (fiberOverPoint x h) :=
  IsTerminal.ofUniqueHom
    (fun y => CostructuredArrow.homMk (homOfLE (leOfHom y.hom).2) (Subsingleton.elim _ _))
    (fun _ _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))

variable {M : Type w} [Category.{z} M] [ModelCategory M]
variable [IsLocallyPresentable.{u} M]

set_option backward.isDefEq.respectTransparency false in
private theorem fiberLan_app {a : P} (x : Intervals P)
    {X Y : Set.Iic a ⥤ M} (f : X ⟶ Y)
    (h : ∀ b, cofibrations M (f.app b) ∧ weakEquivalences M (f.app b)) :
    cofibrations M (((fiberInclusion a).lan.map f).app x) ∧
      weakEquivalences M (((fiberInclusion a).lan.map f).app x) := by
  classical
  let k := fiberInclusion a
  let β := k.lanUnit (H := M)
  by_cases hx : OrderDual.ofDual x.1.1 ≤ a
  · let q : CostructuredArrow k x := fiberOverPoint x hx
    let compare (T : Set.Iic a ⥤ M) : T.obj q.left ⟶ (k.lan.obj T).obj x :=
      (β.app T).app q.left ≫ (k.lan.obj T).map q.hom
    have hi (T : Set.Iic a ⥤ M) : IsIso (compare T) := by
      let e := k.leftKanExtensionObjIsoColimit T x
      have key : compare T ≫ e.hom = colimit.ι (CostructuredArrow.proj k x ⋙ T) q := by
        change ((k.leftKanExtensionUnit T).app q.left ≫ (k.leftKanExtension T).map q.hom) ≫
          (k.leftKanExtensionObjIsoColimit T x).hom = _
        rw [Category.assoc]
        exact Functor.leftKanExtensionUnit_leftKanExtension_map_leftKanExtensionObjIsoColimit_hom k T x q
      have : IsIso (colimit.ι (CostructuredArrow.proj k x ⋙ T) q) :=
        isIso_ι_of_isTerminal (fiberOverPointTerminal x hx) _
      have hi : IsIso (compare T ≫ e.hom) := by rwa [key]
      have : IsIso e.hom := e.isIso_hom
      exact IsIso.of_isIso_comp_right _ e.hom
    have eq : compare X ≫ (k.lan.map f).app x = f.app q.left ≫ compare Y := by
      have hn : f.app q.left ≫ (β.app Y).app q.left =
          (β.app X).app q.left ≫ (k.lan.map f).app (k.obj q.left) :=
        NatTrans.congr_app (β.naturality f) q.left
      dsimp only [compare]
      rw [Category.assoc, (k.lan.map f).naturality q.hom, ← Category.assoc, ← hn,
        Category.assoc]
    have := hi X
    have := hi Y
    have key : (k.lan.map f).app x = inv (compare X) ≫ f.app q.left ≫ compare Y := by
      rw [← eq, IsIso.inv_hom_id_assoc]
    exact key.symm ▸ ⟨RespectsIso.precomp (cofibrations M) _ _
      (RespectsIso.postcomp (cofibrations M) _ _ (h q.left).1),
      RespectsIso.precomp (weakEquivalences M) _ _
        (RespectsIso.postcomp (weakEquivalences M) _ _ (h q.left).2)⟩
  · have : IsEmpty (CostructuredArrow k x) :=
      ⟨fun q => hx (leOfHom q.hom).1⟩
    have hi (T : Set.Iic a ⥤ M) : IsInitial ((k.lan.obj T).obj x) :=
      IsInitial.ofIso
        (isColimitEquivIsInitialOfIsEmpty _ _ (colimit.isColimit (CostructuredArrow.proj k x ⋙ T)))
        (k.leftKanExtensionObjIsoColimit T x).symm
    let f' := (k.lan.map f).app x
    have : IsIso f' := by
      have eq : f' = ((hi X).uniqueUpToIso (hi Y)).hom := (hi X).hom_ext _ _
      rw [eq]
      infer_instance
    exact ⟨(cofibrations M).of_isIso f', (weakEquivalences M).of_isIso f'⟩

private theorem fiber_isInjectivelyFibrant {a : P} {F : Intervals P ⥤ M}
    (hF : IsInjectivelyFibrant F) : IsInjectivelyFibrant (fiberInclusion a ⋙ F) := by
  intro X Y f hf
  apply (((fiberInclusion a).lanAdjunction M).hasLiftingProperty_iff f
    ((Functor.isTerminalConst (Intervals P) terminalIsTerminal).from F)).1
  exact hF ((fiberInclusion a).lan.map f)
    ⟨fun x => (fiberLan_app x f (fun b => ⟨hf.1 b, hf.2 b⟩)).1,
     fun x => (fiberLan_app x f (fun b => ⟨hf.1 b, hf.2 b⟩)).2⟩

private def fiberTop (a : P) : Set.Iic a := ⟨a, le_rfl⟩

private def toFiberTop {a : P} (b : Set.Iic a) : b ⟶ fiberTop a :=
  homOfLE b.2

private def fiberTopTerminal (a : P) : IsTerminal (fiberTop a) :=
  IsTerminal.ofUniqueHom toFiberTop (fun _ _ => Subsingleton.elim _ _)

variable {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]
  (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)

include hI hJ

open Functor in
private theorem fiber_comparison_weak {a : P} {F : Intervals P ⥤ M}
    (c : Cone (fiberInclusion a ⋙ F)) (h : ∀ b, WeakEquivalence (c.π.app b))
    (R : InjectiveFibrantReplacement F) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := M)
    WeakEquivalence (limit.lift (fiberInclusion a ⋙ R.diagram)
      ((Cone.postcompose (whiskerLeft (fiberInclusion a) R.hom)).obj c)) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  let k := fiberInclusion a
  let T : InjectiveFibrantReplacement (k ⋙ F) :=
    { diagram := k ⋙ R.diagram
      hom := whiskerLeft k R.hom
      weakEquivalence := fun b => R.weakEquivalence (k.obj b)
      fibrant := fiber_isInjectivelyFibrant R.fibrant }
  change WeakEquivalence (T.comparison c)
  exact (isHomotopyLimit_iff_of_injectiveReplacement hI hJ c T).1
    (isHomotopyLimit_of_isTerminal (fiberTopTerminal a) c h)

/-- **HTT Lemma A.3.6.14.** The original transformation exhibits the
homotopy right Kan extension along the first projection. The conclusion
computes its actual right adjoint transpose after any injective fibrant
replacement of the original diagram. -/
theorem weakEquivalence_rightKanTranspose (G : Pᵒᵖ ⥤ M) (F : Intervals P ⥤ M)
    (α : projection P ⋙ G ⟶ F) (hα : diagramWeakEquivalences (Intervals P) M α)
    (R : InjectiveFibrantReplacement F) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := M)
    diagramWeakEquivalences Pᵒᵖ M
      (((projection P).ranAdjunction M).homEquiv G R.diagram (α ≫ R.hom)) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  let π := projection P
  let χ := (π.ranAdjunction M).homEquiv G R.diagram (α ≫ R.hom)
  have hχ : Functor.whiskerLeft π χ ≫ π.ranCounit.app R.diagram = α ≫ R.hom := by
    have hs : ((π.ranAdjunction M).homEquiv G R.diagram).symm χ = α ≫ R.hom :=
      Equiv.symm_apply_apply _ _
    rw [Adjunction.homEquiv_counit, Functor.ranAdjunction_counit] at hs
    ext b
    exact NatTrans.congr_app hs b
  intro a
  let k := fiberInclusion a.unop
  let l := fiberToComma a.unop
  let D := StructuredArrow.proj a π ⋙ R.diagram
  let c : Cone (k ⋙ F) :=
    { pt := G.obj a
      π :=
        { app := fun b => α.app (k.obj b)
          naturality := by
            intro b b' f
            have hid : (projection P).map (k.map f) = 𝟙 a := Subsingleton.elim _ _
            have hn := α.naturality (k.map f)
            change G.map ((projection P).map (k.map f)) ≫ _ = _ at hn
            rw [hid] at hn
            change G.map (𝟙 a) ≫ α.app (k.obj b') = α.app (k.obj b) ≫ F.map (k.map f) at hn
            rw [G.map_id] at hn
            exact hn } }
  have : l.Initial := fiberToComma_initial a.unop
  have h := fiber_comparison_weak hI hJ c
    (fun b => (weakEquivalence_iff _).2 (hα (k.obj b))) R
  let e := π.ranObjObjIsoLimit R.diagram a
  have key : χ.app a ≫ e.hom ≫ limit.pre D l =
      limit.lift (k ⋙ R.diagram) ((Cone.postcompose (Functor.whiskerLeft k R.hom)).obj c) := by
    apply limit.hom_ext
    intro b
    have hab : (l.obj b).hom = 𝟙 a := Subsingleton.elim _ _
    change (χ.app a ≫ e.hom ≫ limit.pre D l) ≫ limit.π (l ⋙ D) b =
      limit.lift (k ⋙ R.diagram) ((Cone.postcompose (Functor.whiskerLeft k R.hom)).obj c) ≫
        limit.π (k ⋙ R.diagram) b
    rw [Category.assoc, Category.assoc, limit.pre_π, limit.lift_π]
    have he : e.hom ≫ limit.π D (l.obj b) =
        (π.ranCounit.app R.diagram).app (k.obj b) := by
      change (π.ranObjObjIsoLimit R.diagram a).hom ≫ limit.π D (l.obj b) = _
      rw [Functor.ranObjObjIsoLimit_hom_π, hab]
      change (π.ran.obj R.diagram).map (𝟙 a) ≫ (π.ranCounit.app R.diagram).app (k.obj b) = _
      exact (congrArg (fun f : (π.ran.obj R.diagram).obj a ⟶ (π.ran.obj R.diagram).obj a =>
        f ≫ (π.ranCounit.app R.diagram).app (k.obj b)) ((π.ran.obj R.diagram).map_id a)).trans
          (Category.id_comp _)
    rw [he]
    exact NatTrans.congr_app hχ (k.obj b)
  have : WeakEquivalence (χ.app a ≫ e.hom ≫ limit.pre D l) := key ▸ h
  have : WeakEquivalence (e.hom ≫ limit.pre D l) := by infer_instance
  change weakEquivalences M (χ.app a)
  exact (weakEquivalence_iff _).1 (weakEquivalence_of_postcomp (χ.app a) (e.hom ≫ limit.pre D l))

/-- The existence form of HTT Lemma A.3.6.14. The weak-equivalence witness
uses the actual transpose of the given transformation, as in HTT §A.2.8. -/
theorem exists_injectiveReplacement_rightKanTranspose (G : Pᵒᵖ ⥤ M)
    (F : Intervals P ⥤ M) (α : projection P ⋙ G ⟶ F)
    (hα : diagramWeakEquivalences (Intervals P) M α) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := M)
    ∃ R : InjectiveFibrantReplacement F, diagramWeakEquivalences Pᵒᵖ M
      (((projection P).ranAdjunction M).homEquiv G R.diagram (α ≫ R.hom)) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hI hJ F
  exact ⟨R, weakEquivalence_rightKanTranspose hI hJ G F α hα R⟩

end HigherToposTheory.IntervalProjection
