module

public import HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
public import HigherToposTheory.Chapter3.MarkedStraighteningRestriction
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
public import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import all HigherToposTheory.Chapter3.CartesianEquivalenceExteriorProduct
public import HigherToposTheory.Chapter3.CartesianPushoutProducts
import all HigherToposTheory.Chapter3.CartesianPushoutProducts
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence

/-!
# The marked straightening comparison for the attachment parameter

The two projections define the map used in HTT Proposition 3.2.1.13 with
one base equal to a point. The parameter of the mapping-simplex attachment
is minimally marked, and its simplex factor is maximally marked.
-/

public section

open CategoryTheory Limits SSet MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

variable {S : SSet.{u}}

private abbrev basePoint := straighteningBasePoint.{u}

private abbrev st (S : SSet.{u}) :=
  coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))

private abbrev collapse (S : SSet.{u}) :=
  coherentRealization.map (straighteningToPoint S) ≫ 𝟙 (coherentRealization.obj basePoint)

/-- The actual product of a fixed marked set with a slice object, over the
base of the second factor. -/
@[expose] def markedAttachmentProduct (A : MarkedSSet.{u}) :
    MarkedSSetOver S ⥤ MarkedSSetOver S where
  obj X := Over.mk (snd A X.left ≫ X.hom)
  map {X Y} f := Over.homMk (A ◁ f.left) (by
    change (A ◁ f.left) ≫ snd A Y.left ≫ Y.hom = snd A X.left ≫ X.hom
    rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, Over.w])
  map_id X := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_id _ _)
  map_comp f g := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The product used in the attachment is the actual exterior product with
the point-based parameter, transported along the second base projection. -/
def markedAttachmentProductIso (A : MarkedSSet.{u}) :
    (exteriorProductBifunctor straighteningBasePoint.{u} S).obj (pointProbe.obj A) ⋙
      Over.map (sharp.map (pointProductIso S).hom) ≅ markedAttachmentProduct (S := S) A :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ (snd A.obj X.left.obj ≫ X.hom.hom) =
      (straighteningToPoint A.obj ⊗ₘ X.hom.hom) ≫ snd basePoint S
    rw [Category.id_comp, CartesianMonoidalCategory.tensorHom_snd])) (fun {X Y} f ↦
      Over.OverMorphism.ext (by
        change (A ◁ f.left) ≫ 𝟙 _ = 𝟙 _ ≫ (A ◁ f.left)
        simp))

private def second (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    (markedAttachmentProduct A).obj X ⟶ X :=
  Over.homMk (snd A X.left) rfl

private def collapseFirst (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    (Over.map (sharp.map (straighteningToPoint S))).obj ((markedAttachmentProduct A).obj X) ⟶
      pointProbe.obj A :=
  Over.homMk (fst A X.left) (isTerminalSharpPoint.hom_ext _ _)

private def first (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    (st S).obj ((markedAttachmentProduct A).obj X) ⟶
        (restrict (collapse S)).obj ((st basePoint).obj (pointProbe.obj A)) :=
  (extendAdjunction (collapse S)).homEquiv _ _
    ((coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)).inv.app _ ≫
      (st basePoint).map (collapseFirst A X))

set_option backward.isDefEq.respectTransparency false in
private theorem first_naturality (A : MarkedSSet.{u}) {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (st S).map ((markedAttachmentProduct A).map f) ≫ first A Y = first A X := by
  let k := (markedAttachmentProduct A).map f
  let P := Over.map (sharp.map (straighteningToPoint S))
  let e := coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)
  let adj := extendAdjunction (collapse S)
  have h : P.map k ≫ collapseFirst A Y = collapseFirst A X :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.whiskerLeft_fst _ _)
  change (st S).map k ≫ adj.homEquiv _ _ (e.inv.app _ ≫ (st basePoint).map (collapseFirst A Y)) =
    adj.homEquiv _ _ (e.inv.app _ ≫ (st basePoint).map (collapseFirst A X))
  rw [← adj.homEquiv_naturality_left]
  have hc :
      ((st S) ⋙ extend (collapse S)).map k ≫
        e.inv.app _ ≫ (st basePoint).map (collapseFirst A Y) =
      e.inv.app _ ≫ (st basePoint).map (collapseFirst A X) := by
    rw [← Category.assoc, e.inv.naturality, Category.assoc]
    change e.inv.app _ ≫ (st basePoint).map (P.map k) ≫ (st basePoint).map (collapseFirst A Y) = _
    rw [← CategoryTheory.Functor.map_comp, h]
  exact congrArg (adj.homEquiv ((st S).obj ((markedAttachmentProduct A).obj X))
    ((st basePoint).obj (pointProbe.obj A))) hc

/-- The point-straightened parameter evaluated at the collapsed label. -/
def markedStraighteningAttachmentParameter (A : MarkedSSet.{u}) (b : coherentRealization.obj S) :
    MarkedSSet.{u} :=
  ((restrict (collapse S)).obj ((st basePoint).obj (pointProbe.obj A))).value b

/-- The canonical comparison to the product of point straightening of the
parameter and base straightening of the second factor. The first factor
retains its label in the coherent realization of the point. -/
def markedStraighteningAttachmentProductComparison (A : MarkedSSet.{u})
    (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    ((coherentMarkedStraighteningFunctor (𝟙 _)).obj ((markedAttachmentProduct A).obj X)).value b ⟶
      markedStraighteningAttachmentParameter A b ⊗ ((coherentMarkedStraighteningFunctor (𝟙 _)).obj X).value b :=
  lift (component (first A X) b) (component ((st S).map (second A X)) b)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical comparison in the slice factor. -/
theorem markedStraighteningAttachmentProductComparison_naturality
    (A : MarkedSSet.{u}) {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (b : coherentRealization.obj S) :
    component ((coherentMarkedStraighteningFunctor (𝟙 _)).map ((markedAttachmentProduct A).map f)) b ≫
        markedStraighteningAttachmentProductComparison A Y b =
      markedStraighteningAttachmentProductComparison A X b ≫
        (markedStraighteningAttachmentParameter A b ◁ component ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) b) := by
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  have h : (markedAttachmentProduct A).map f ≫ second A Y = second A X ≫ f :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.whiskerLeft_snd _ _)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [markedStraighteningAttachmentProductComparison, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerLeft_fst]
    change E.map ((st S).map ((markedAttachmentProduct A).map f)) ≫ E.map (first A Y) =
      E.map (first A X)
    rw [← CategoryTheory.Functor.map_comp, first_naturality]
  · simp only [markedStraighteningAttachmentProductComparison, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]
    change E.map ((st S).map ((markedAttachmentProduct A).map f)) ≫
        E.map ((st S).map (second A Y)) =
      E.map ((st S).map (second A X)) ≫ E.map ((st S).map f)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

set_option backward.isDefEq.respectTransparency false in
/-- For the marked point parameter the canonical projection comparison is
an isomorphism over every base and at every label. -/
theorem isIso_markedStraighteningAttachmentProductComparison_point
    (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    IsIso (markedStraighteningAttachmentProductComparison (flat.obj (Δ[0] : SSet.{u})) X b) := by
  let U := flat.obj (Δ[0] : SSet.{u})
  let V := markedStraighteningAttachmentParameter U b
  let F := (st basePoint).obj (pointProbe.obj U)
  let a := (collapse S).obj b
  let p := markedPointStraighteningComparison U
  let h := isIso_markedPointStraighteningComparison_of_le_one U 0 (by decide) (Iso.refl _)
  let e : V ≅ U := eqToIso (restrict_value (collapse S) F b) ≪≫
    eqToIso (congrArg F.value (pointObject_unique a)) ≪≫ pointStraighteningIso.app U ≪≫ asIso p
  let t : IsTerminal V := isTerminalFlatStdSimplexZero.ofIso e.symm
  let eX : U ⊗ X.left ≅ X.left :=
    { hom := snd _ _
      inv := lift (isTerminalFlatStdSimplexZero.from _) (𝟙 _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact isTerminalFlatStdSimplexZero.hom_ext _ _
        · simp
      inv_hom_id := CartesianMonoidalCategory.lift_snd _ _ }
  let dX : (markedAttachmentProduct U).obj X ≅ X := Over.isoMk eX rfl
  have hX : IsIso (second U X) := inferInstanceAs (IsIso dX.hom)
  let Y := ((st S).obj X).value b
  let dY : V ⊗ Y ≅ Y :=
    { hom := snd _ _
      inv := lift (t.from _) (𝟙 _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact t.hom_ext _ _
        · simp
      inv_hom_id := CartesianMonoidalCategory.lift_snd _ _ }
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  have eq : markedStraighteningAttachmentProductComparison U X b ≫ dY.hom =
      (st S ⋙ E).map (second U X) := CartesianMonoidalCategory.lift_snd _ _
  have : IsIso (markedStraighteningAttachmentProductComparison U X b ≫ dY.hom) :=
    eq.symm ▸ (st S ⋙ E).map_isIso (second U X)
  let := dY.isIso_hom
  exact IsIso.of_isIso_comp_right _ dY.hom

private theorem absolute_whiskerLeft (A : MarkedSSet.{u}) {X Y : MarkedSSet.{u}}
    {f : X ⟶ Y} (hf : absoluteCartesianEquivalences f) :
    absoluteCartesianEquivalences (A ◁ f) := by
  let P := overPointFunctor.{u}
  let g := exteriorProductSecond (P.obj A) (P.map f)
  let F := Over.map (sharp.map (pointProductIso basePoint).hom)
  have hg : IsCartesianEquivalence (F.map g) :=
    (isCartesianEquivalence_map_baseIso_iff (pointProductIso basePoint) g).2
      (isCartesianEquivalence_exteriorProductSecond _ _ hf)
  let e : F.obj ((exteriorProduct (P.obj X)).obj (P.obj A)) ≅ P.obj (A ⊗ X) :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let d : F.obj ((exteriorProduct (P.obj Y)).obj (P.obj A)) ≅ P.obj (A ⊗ Y) :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  change cartesianEquivalences _ (P.map (A ◁ f))
  have h : F.map g ≫ d.hom = e.hom ≫ P.map (A ◁ f) :=
    Over.OverMorphism.ext (by change (A ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (A ◁ f); simp)
  apply (cartesianEquivalences _).of_precomp e.hom _ (isCartesianEquivalence_of_isIso _)
  rw [← h]
  exact (cartesianEquivalences _).comp_mem _ _ hg (isCartesianEquivalence_of_isIso _)

/-- The original straightening of the marked final-vertex map into a sharp
simplex is in the projective trivial lifting class, also after taking the
actual product with the parameter. This applies to the last face as well
as to the full simplex. -/
theorem markedStraighteningSharpProduct_finalVertex_lifting
    (A : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) :
    projectiveTrivialCofibrations (coherentRealization.obj S)
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (sliceCell (markedFinalVertex n) σ)) ∧
    projectiveTrivialCofibrations (coherentRealization.obj S)
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map
        ((markedAttachmentProduct A).map (sliceCell (markedFinalVertex n) σ))) :=
  ⟨coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) _
      (markedAnodyne_markedFinalVertex n),
    coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) _
      (markedAnodyne_whiskerLeft (markedAnodyne_markedFinalVertex n) A)⟩

/-- In the comparison square for a slice map, objectwise
Cartesian equivalence of the two original straightening maps reduces the
comparison on the target to the comparison on the source. -/
theorem markedStraighteningAttachmentProductComparison_iff
    (A : MarkedSSet.{u}) {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (b : coherentRealization.obj S)
    (hX : absoluteCartesianEquivalences
      (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map ((markedAttachmentProduct A).map f)) b))
    (hY : absoluteCartesianEquivalences
      (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) b)) :
    absoluteCartesianEquivalences (markedStraighteningAttachmentProductComparison A Y b) ↔
    absoluteCartesianEquivalences (markedStraighteningAttachmentProductComparison A X b) := by
  let W := absoluteCartesianEquivalences.{u}
  let h := markedStraighteningAttachmentProductComparison_naturality A f b
  have hr := absolute_whiskerLeft (markedStraighteningAttachmentParameter A b) hY
  exact ⟨fun ht ↦ W.of_postcomp _ _ hr (h ▸ W.comp_mem _ _ hX ht),
    fun hs ↦ W.of_precomp _ _ hX (h.symm ▸ W.comp_mem _ _ hs hr)⟩

/-- Apply the comparison square to the two sharp attachment simplices. The
explicit hypothesis is the conversion from the projective lifting class to
the objectwise weak class at the chosen label. -/
theorem markedStraighteningSharpProduct_finalVertex_iff
    (A : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S)
    (b : coherentRealization.obj S)
    (hEval : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
      (p : F ⟶ G), projectiveTrivialCofibrations (coherentRealization.obj S) p →
        absoluteCartesianEquivalences (component p b)) :
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison A (MarkedSSetOver.mk (sharp.obj _) σ) b) ↔
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison A
        (MarkedSSetOver.mk (flat.obj (Δ[0] : SSet.{u})) ((markedFinalVertex n).hom ≫ σ)) b) := by
  let f := sliceCell (markedFinalVertex n) σ
  obtain ⟨h₁, h₂⟩ := markedStraighteningSharpProduct_finalVertex_lifting A σ
  exact markedStraighteningAttachmentProductComparison_iff A f b (hEval _ h₂) (hEval _ h₁)

end

end HigherToposTheory
