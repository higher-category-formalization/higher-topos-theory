module

public import HigherToposTheory.Chapter5.StrictKanProductCones
public import HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

/-!
# Strict diagrams that preserve finite products

A map of simplicial sets preserves finite products when it sends every product diagram on a finite
set of objects to a product diagram (`IsFiniteProductPreserving`). This property is invariant
under homotopy of maps between ∞-categories. For a strict diagram `F` of Kan complexes on a small
category with finite products, the map from the nerve to spaces given by `F` has the property
exactly when `F` preserves finite products up to weak homotopy equivalence
(`isFiniteProductPreserving_strictKanDiagramNerve_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

namespace StrictProductDiagrams

variable {A : Type u} {C : Type u} [SmallCategory C]

private abbrev LeftPoint := Discrete PUnit.{u + 1}

private abbrev RightPoint := ULift.{u} (Fin 1)

/-- A map to the nerve of a thin category is determined by its values on vertices. -/
private theorem nerve_ext_of_isThin {X : SSet.{u}} {D : Type u} [SmallCategory D]
    [Quiver.IsThin D] {f g : X ⟶ nerve D}
    (h : ∀ x : X _⦋0⦌, nerveEquiv (f.app _ x) = nerveEquiv (g.app _ x)) : f = g := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  have hv (k : X ⟶ nerve D) (i : Fin (n + 1)) :
      (show ComposableArrows D n from k.app (op ⦋n⦌) x).obj i =
        nerveEquiv (k.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)) := by
    rw [NatTrans.naturality_apply]
    rfl
  exact CategoryTheory.Functor.ext (fun i ↦ (hv f i).trans ((h _).trans (hv g i).symm))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private instance : Quiver.IsThin (Join LeftPoint.{u} (Discrete A)) := fun x y ↦
  match x, y with
  | .left _, .left _ => ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg ULift.up (Subsingleton.elim f g)⟩
  | .right _, .right _ => ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg ULift.up (Subsingleton.elim f g)⟩
  | .left _, .right _ => inferInstanceAs (Subsingleton PUnit)
  | .right _, .left _ => inferInstanceAs (Subsingleton PEmpty)

private instance {D : Type u} [SmallCategory D] [Quiver.IsThin D] : Quiver.IsThin Dᵒᵖ :=
  fun _ _ ↦ ⟨fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- The reversal of the join of a point with a set. -/
private def reversal (A : Type u) :
    Join (Discrete A)ᵒᵖ RightPoint.{u} ⥤ (Join LeftPoint.{u} (Discrete A))ᵒᵖ :=
  Join.mkFunctor (Join.inclRight LeftPoint.{u} (Discrete A)).op
    ((Functor.const _).obj (op (Join.left ⟨PUnit.unit⟩)))
    { app := fun p ↦ (Join.edge (⟨PUnit.unit⟩ : LeftPoint.{u}) p.1.unop).op
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem inl_join_inv (X Y : Type u) [SmallCategory X] [SmallCategory Y] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso X Y).inv = nerveMap (Join.inclLeft X Y) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl X Y

private theorem inr_join_inv (X Y : Type u) [SmallCategory X] [SmallCategory Y] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso X Y).inv = nerveMap (Join.inclRight X Y) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr X Y

private theorem op_nerveMap {X Y : Type u} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y) :
    opFunctor.map (nerveMap F) ≫ (nerveOpIso Y).inv = (nerveOpIso X).inv ≫ nerveMap F.op := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `(Δ⁰ ⋆ K)ᵒᵖ ≅ Kᵒᵖ ⋆ Δ⁰`. -/
private abbrev coneOp (K : SSet.{u}) :
    (simplicialJoin (Δ[0] : SSet.{u}) K).op ≅ simplicialJoin K.op (Δ[0] : SSet.{u}) :=
  simplicialLeftConeOpIso K

private theorem inl_coneOp_inv (K : SSet.{u}) :
    simplicialJoinInl K.op Δ[0] ≫ (coneOp K).inv =
      opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) K) :=
  simplicialLeftConeOpIso_inv_diagram K

private theorem inr_coneOp_inv (K : SSet.{u}) :
    simplicialJoinInr K.op Δ[0] ≫ (coneOp K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom))
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) K)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K.op)
        (stdSimplex.opIso ⦋0⦌).hom))).symm

/-- The nerve of a join with a point on the right, as a right cone. -/
private def rightCone (X : Type u) [SmallCategory X] :
    nerve (Join X RightPoint.{u}) ≅ simplicialJoin (nerve X) (Δ[0] : SSet.{u}) :=
  nerveJoinIso X RightPoint.{u} ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (SSet.stdSimplex.isoNerve.{u} 0).symm)

private theorem inclLeft_rightCone (X : Type u) [SmallCategory X] :
    nerveMap (Join.inclLeft X RightPoint.{u}) ≫ (rightCone X).hom = simplicialJoinInl _ _ := by
  rw [← inl_join_inv, rightCone, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)

private theorem inclRight_rightCone (X : Type u) [SmallCategory X] :
    nerveMap (Join.inclRight X RightPoint.{u}) ≫ (rightCone X).hom =
      (SSet.stdSimplex.isoNerve.{u} 0).inv ≫ simplicialJoinInr _ _ := by
  rw [← inr_join_inv, rightCone, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact simplicialJoinInr_naturality _ _

/-- The nerve of a join with a point on the left, as a left cone. -/
private def leftCone (A : Type u) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶
      nerve (Join LeftPoint.{u} (Discrete A)) :=
  simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : LeftPoint.{u}) ×ₘ 𝟙 _) ≫
    (nerveJoinIso LeftPoint.{u} (Discrete A)).inv

private theorem inl_leftCone (A : Type u) : simplicialJoinInl _ _ ≫ leftCone A =
    nervePoint (⟨PUnit.unit⟩ : LeftPoint.{u}) ≫
      nerveMap (Join.inclLeft LeftPoint.{u} (Discrete A)) := by
  rw [leftCone, ← inl_join_inv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (simplicialJoinInl_naturality _ _)).trans (Category.assoc _ _ _))

private theorem inr_leftCone (A : Type u) : simplicialJoinInr _ _ ≫ leftCone A =
    nerveMap (Join.inclRight LeftPoint.{u} (Discrete A)) := by
  rw [leftCone, ← inr_join_inv]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((simplicialJoinInr_naturality _ _).trans (Category.id_comp _)))

/-- The opposite of the left cone on a set is the nerve of the reversal of the join. -/
private theorem reversal_nerve (A : Type u) :
    (rightCone (Discrete A)ᵒᵖ).hom ≫
      simplicialJoinBifunctor.map ((nerveOpIso (Discrete A)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (coneOp (nerve (Discrete A))).inv ≫ opFunctor.map (leftCone A) ≫ (nerveOpIso _).inv =
      nerveMap (reversal A) := by
  apply nerve_ext_of_isThin
  intro x
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective x
  obtain a | p := z
  · have h : nerveMap (Join.inclLeft (Discrete A)ᵒᵖ RightPoint.{u}) ≫
        (rightCone (Discrete A)ᵒᵖ).hom ≫
        simplicialJoinBifunctor.map ((nerveOpIso (Discrete A)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (coneOp (nerve (Discrete A))).inv ≫ opFunctor.map (leftCone A) ≫ (nerveOpIso _).inv =
        nerveMap (Join.inclRight LeftPoint.{u} (Discrete A)).op := by
      rw [← Category.assoc, inclLeft_rightCone, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), inl_coneOp_inv,
        ← Category.assoc (opFunctor.map _), ← Functor.map_comp, inr_leftCone, op_nerveMap,
        Iso.hom_inv_id_assoc]
    exact congrArg nerveEquiv congr(($h).app (op ⦋0⦌) (nerveEquiv.symm a))
  · have h : nerveMap (Join.inclRight (Discrete A)ᵒᵖ RightPoint.{u}) ≫
        (rightCone (Discrete A)ᵒᵖ).hom ≫
        simplicialJoinBifunctor.map ((nerveOpIso (Discrete A)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (coneOp (nerve (Discrete A))).inv ≫ opFunctor.map (leftCone A) ≫ (nerveOpIso _).inv =
        ((SSet.stdSimplex.isoNerve.{u} 0).inv ≫ (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (nervePoint (⟨PUnit.unit⟩ : LeftPoint.{u})) ≫ (nerveOpIso _).inv) ≫
            nerveMap (Join.inclLeft LeftPoint.{u} (Discrete A)).op := by
      rw [← Category.assoc, inclRight_rightCone, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, ← Category.assoc (simplicialJoinInr _ _), inr_coneOp_inv,
        Category.assoc, ← Category.assoc (opFunctor.map _), ← Functor.map_comp, inl_leftCone,
        Functor.map_comp, Category.assoc, op_nerveMap]
      simp only [Category.assoc]
    refine (congrArg nerveEquiv congr(($h).app (op ⦋0⦌) (nerveEquiv.symm p))).trans ?_
    exact congrArg (fun z : LeftPoint.{u} ↦ op (Join.left (D := Discrete A) z))
      (Subsingleton.elim _ (⟨PUnit.unit⟩ : LeftPoint.{u}))

private theorem oppositeLimitConeDiagram_nerveLeftCone {G : Discrete A ⥤ C} (t : Cone G) :
    simplicialJoinBifunctor.map ((nerveOpIso (Discrete A)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram (nerveLeftCone t) ≫ (nerveOpIso C).inv =
        nerveCoconeDiagram t.op := by
  have h₁ : nerveLeftCone t = leftCone A ≫ nerveMap (coneFunctor t) :=
    (Category.assoc _ _ _).symm
  have h₂ : oppositeLimitConeDiagram (nerveLeftCone t) =
      (coneOp (nerve (Discrete A))).inv ≫ opFunctor.map (nerveLeftCone t) := rfl
  rw [← cancel_epi (rightCone (Discrete A)ᵒᵖ).hom, h₂, h₁, Functor.map_comp]
  simp only [Category.assoc]
  rw [op_nerveMap]
  have h₃ := congrArg (· ≫ nerveMap (coneFunctor t).op) (reversal_nerve A)
  simp only [Category.assoc] at h₃
  refine h₃.trans (Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (nerveCoconeDiagram_on_join t.op)).trans (Iso.hom_inv_id_assoc _ _)))))
  change nerveMap (reversal A ⋙ (coneFunctor t).op) = _
  refine congrArg nerveMap (CategoryTheory.Functor.ext ?_ ?_)
  · rintro (_ | _) <;> rfl
  · intro x y f
    match x, y, f with
    | .left x, .left y, .up f => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .right x, .right y, .up f => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .left x, .right y, f => exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A product cone of an ordinary category is a product diagram of its nerve. -/
theorem isLimitDiagram_nerveLeftCone {G : Discrete A ⥤ C} {t : Cone G} (ht : IsLimit t) :
    IsLimitDiagram (nerveLeftCone t) := by
  have : (nerve C).op.Quasicategory := quasicategory_op
  have h := (isColimitDiagram_nerveCoconeDiagram_iff t.op).2 ⟨isLimitEquivIsColimitOp ht⟩
  rw [← oppositeLimitConeDiagram_nerveLeftCone] at h
  replace h := (Iff.of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _))).2 h
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2
    ((isColimitDiagram_iff_of_iso (nerveOpIso (Discrete A)) _).2
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (MorphismProperty.of_isIso categoricalEquivalences (nerveOpIso C).inv) _).1 h))

/-- The nerve of a set, moved to the next universe. -/
private def discreteLift {A : Type (u + 1)} {J : Type u} (e : A ≃ J) :
    nerve (Discrete A) ≅ UL.{u}.obj (nerve (Discrete J)) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (show ComposableArrows (Discrete J) d.unop.len from
        (show ComposableArrows (Discrete A) d.unop.len from x) ⋙ (Discrete.equivalence e).functor)
      invFun := fun x ↦ (show ComposableArrows (Discrete A) d.unop.len from
        (show ComposableArrows (Discrete J) d.unop.len from x.down) ⋙
          (Discrete.equivalence e).inverse)
      left_inv := fun x ↦ CategoryTheory.Functor.ext
        (fun i ↦ Discrete.ext (e.symm_apply_apply _)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      right_inv := fun x ↦ congrArg ULift.up (CategoryTheory.Functor.ext
        (fun i ↦ Discrete.ext (e.apply_symm_apply _)) (fun _ _ _ ↦ Subsingleton.elim _ _)) })
    (by intros; rfl)

private theorem isIso_piLift {J : Type} {J' : Type u} (e : J ≃ J') {D : Type*} [Category* D]
    {H : Discrete J' ⥤ D} {c : Cone H} (hc : IsLimit c) [HasProduct fun j ↦ H.obj ⟨e j⟩] :
    IsIso (Pi.lift fun j ↦ c.π.app ⟨e j⟩) := by
  let E := Discrete.equivalence e
  let i : Discrete.functor (fun j ↦ H.obj ⟨e j⟩) ≅ E.functor ⋙ H :=
    Discrete.natIso fun j ↦ Iso.refl _
  let c' : Cone (Discrete.functor fun j ↦ H.obj ⟨e j⟩) :=
    (Cone.postcompose i.inv).obj (c.whisker E.functor)
  have hc' : IsLimit c' :=
    (IsLimit.postcomposeInvEquiv i _).symm (IsLimit.whiskerEquivalence hc E)
  have h : (Pi.lift fun j ↦ c.π.app ⟨e j⟩) =
      (hc'.conePointUniqueUpToIso (limit.isLimit _)).hom := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    refine (limit.lift_π _ _).trans
      (Eq.trans ?_ (hc'.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨j⟩).symm)
    exact (Category.comp_id _).symm
  rw [h]
  infer_instance

/-- The comparison map of a finite product does not depend on the choice of the products. -/
private theorem weakEquivalence_lift_iff {J : Type} {J' : Type u} [Finite J] (e : J ≃ J')
    [HasFiniteProducts C] {G : Discrete J' ⥤ C} {t : Cone G} (ht : IsLimit t) (F : C ⥤ SSet.{u})
    {s : Cone (G ⋙ F)} (hs : IsLimit s) :
    simplicialGeometricWeakEquivalences (hs.lift (F.mapCone t)) ↔
      simplicialGeometricWeakEquivalences (piComparison F fun j ↦ G.obj ⟨e j⟩) := by
  have h2 : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let a : t.pt ⟶ ∏ᶜ fun j ↦ G.obj ⟨e j⟩ := Pi.lift fun j ↦ t.π.app ⟨e j⟩
  let b : s.pt ⟶ ∏ᶜ fun j ↦ F.obj (G.obj ⟨e j⟩) := Pi.lift fun j ↦ s.π.app ⟨e j⟩
  have ha : IsIso a := isIso_piLift e ht
  have hb : IsIso b := isIso_piLift e hs
  have h : hs.lift (F.mapCone t) ≫ b = F.map a ≫ piComparison F fun j ↦ G.obj ⟨e j⟩ := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Category.assoc, piComparison_comp_π, ← F.map_comp]
    have h₁ : b ≫ Pi.π _ j = s.π.app ⟨e j⟩ := limit.lift_π _ _
    have h₂ : a ≫ Pi.π _ j = t.π.app ⟨e j⟩ := limit.lift_π _ _
    rw [h₁, h₂]
    exact hs.fac (F.mapCone t) ⟨e j⟩
  refine (simplicialGeometricWeakEquivalences.postcomp_iff _ b
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)).symm.trans ?_
  rw [h]
  exact simplicialGeometricWeakEquivalences.precomp_iff _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)

private theorem isLimitDiagram_reindex {K K' X : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram f ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f) :=
  isLimitDiagram_iff_of_iso e f

/-- The lift of a cone of the nerve to the next universe. -/
private def raisedCone {K X : SSet.{u}} (q : simplicialLeftCone K ⟶ X) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (UL.{u}.obj K) ⟶ UL.{u}.obj X :=
  (liftLeftConeIso.{u, u + 1} K).inv ≫ UL.{u}.map q

private theorem raisedCone_base {K X : SSet.{u}} (q : simplicialLeftCone K ⟶ X) :
    simplicialJoinInr _ _ ≫ raisedCone q = UL.{u}.map (simplicialLeftConeDiagram.app K ≫ q) := by
  have h : simplicialJoinInr _ _ ≫ (liftLeftConeIso.{u, u + 1} K).inv =
      UL.{u}.map (simplicialLeftConeDiagram.app K) :=
    (Iso.comp_inv_eq _).2 (liftLeftConeIso_inclusion.{u, u + 1} K).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ UL.{u}.map q) h).trans (UL.{u}.map_comp _ _).symm)

/-- The cones in spaces given by the chosen products of `C` test preservation of products up to
weak homotopy equivalence. -/
private theorem isLimitDiagram_raisedCone_comp_iff {J : Type} {J' : Type u} [Finite J] (e : J ≃ J')
    [HasFiniteProducts C] {G : Discrete J' ⥤ C} {t : Cone G} (ht : IsLimit t) (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) :
    IsLimitDiagram (raisedCone (nerveLeftCone t) ≫ strictKanDiagramNerve F hF) ↔
      simplicialGeometricWeakEquivalences (piComparison F fun j ↦ G.obj ⟨e j⟩) := by
  have h : raisedCone (nerveLeftCone t) ≫ strictKanDiagramNerve F hF =
      strictKanCone (nerveLeftCone t) F hF := Category.assoc _ _ _
  rw [← weakEquivalence_lift_iff e ht F (limit.isLimit (G ⋙ F)),
    ← isLimitDiagram_strictKanCone_discrete_iff t F hF (limit.isLimit (G ⋙ F))]
  exact Iff.of_eq (congrArg IsLimitDiagram h)

private theorem exists_isLimit [HasFiniteProducts C] {J : Type u} [Finite J]
    (G : Discrete J ⥤ C) : ∃ t : Cone G, Nonempty (IsLimit t) :=
  ⟨limit.cone G, ⟨limit.isLimit G⟩⟩

private theorem isLimitDiagram_raisedCone {J : Type u} {G : Discrete J ⥤ C} {t : Cone G}
    (ht : IsLimit t) : IsLimitDiagram (raisedCone (nerveLeftCone t)) :=
  isLimitDiagram_printedYonedaLiftedCone _ (isLimitDiagram_nerveLeftCone ht)

end StrictProductDiagrams

open StrictProductDiagrams

/-- A map of simplicial sets preserves finite products if it sends every product diagram on a
finite set of objects to a product diagram. -/
@[expose]
def IsFiniteProductPreserving {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (A : Type u) [Finite A] (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X),
    IsProductDiagram q → IsProductDiagram (q ≫ f)

/-- Preservation of finite products is invariant under homotopy of functors to spaces. -/
theorem isFiniteProductPreserving_iff_of_areHomotopic {X : SSet.{u + 1}}
    {f g : X ⟶ spaces.{u}} (h : AreHomotopic f g) :
    IsFiniteProductPreserving f ↔ IsFiniteProductPreserving g :=
  forall₄_congr fun _ _ q _ ↦ isLimitDiagram_iff_of_areHomotopic_spaces (h.comp_left q)

section Criterion

variable {C : Type u} [SmallCategory C] [HasFiniteProducts C] {F : C ⥤ SSet.{u}}
  {hF : ∀ c, (F.obj c).KanComplex} {J : Type} {J' : Type u} {A : Type (u + 1)}

private theorem weakEquivalence_of_preserves [Finite J] (e : J ≃ J') (a : A ≃ J')
    (G : Discrete J' ⥤ C) (h : IsFiniteProductPreserving (strictKanDiagramNerve F hF)) :
    simplicialGeometricWeakEquivalences (piComparison F fun j ↦ G.obj ⟨e j⟩) := by
  have : Finite J' := Finite.of_equiv J e
  have : Finite A := Finite.of_equiv J' a.symm
  obtain ⟨t, ⟨ht⟩⟩ := exists_isLimit G
  let r := raisedCone (nerveLeftCone t)
  have hr : IsLimitDiagram r := isLimitDiagram_raisedCone ht
  have h₁ : IsLimitDiagram ((simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (discreteLift a).hom) ≫ r) ≫ strictKanDiagramNerve F hF) :=
    h A _ ((isLimitDiagram_reindex (discreteLift a) r).1 hr)
  have h₂ : IsLimitDiagram (r ≫ strictKanDiagramNerve F hF) :=
    (isLimitDiagram_reindex (discreteLift a) _).2
      ((Iff.of_eq (congrArg IsLimitDiagram (Category.assoc _ _ _))).1 h₁)
  exact (isLimitDiagram_raisedCone_comp_iff e ht F hF).1 h₂

private theorem isLimitDiagram_of_weakEquivalence [Finite J] (e : J ≃ J') (a : A ≃ J')
    (h : ∀ G : Discrete J' ⥤ C,
      simplicialGeometricWeakEquivalences (piComparison F fun j ↦ G.obj ⟨e j⟩))
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ UL.{u}.obj (nerve C))
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ strictKanDiagramNerve F hF) := by
  have : (UL.{u}.obj (nerve C)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : Finite J' := Finite.of_equiv J e
  let q' := simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (discreteLift a).symm.hom) ≫ q
  have hq' : IsLimitDiagram q' := (isLimitDiagram_reindex (discreteLift a).symm q).1 hq
  obtain ⟨G, hG⟩ := (ordinaryNerveMapEquiv (Discrete J') C).surjective
    (fullyFaithfulSSetULift.preimage (simplicialJoinInr _ _ ≫ q'))
  replace hG : nerveMap G = fullyFaithfulSSetULift.preimage (simplicialJoinInr _ _ ≫ q') := hG
  obtain ⟨t, ⟨ht⟩⟩ := exists_isLimit G
  let r := raisedCone (nerveLeftCone t)
  have hr : IsLimitDiagram r := isLimitDiagram_raisedCone ht
  have hb : simplicialJoinInr _ _ ≫ q' = simplicialJoinInr _ _ ≫ r := by
    refine Eq.trans ?_ (raisedCone_base _).symm
    refine Eq.trans ?_ (congrArg UL.{u}.map (simplicialLeftConeDiagram_nerveLeftCone t)).symm
    exact ((congrArg UL.{u}.map hG).trans (fullyFaithfulSSetULift.map_preimage _)).symm
  have h₂ : IsLimitDiagram (r ≫ strictKanDiagramNerve F hF) :=
    (isLimitDiagram_raisedCone_comp_iff e ht F hF).2 (h G)
  have h₃ : IsLimitDiagram (q' ≫ strictKanDiagramNerve F hF) :=
    isLimitDiagram_comp_of_base_eq (K := UL.{u}.obj (nerve (Discrete J')))
      (strictKanDiagramNerve F hF) hb hq' hr h₂
  exact (isLimitDiagram_reindex (discreteLift a).symm _).2
    ((Iff.of_eq (congrArg IsLimitDiagram (Category.assoc _ _ _))).1 h₃)

end Criterion

/-- Let `C` be a small category with finite products and let `F` be a strict diagram of Kan
complexes on `C`. The functor from the nerve of `C` to spaces given by `F` preserves finite
products exactly when `F` preserves finite products up to weak homotopy equivalence. -/
theorem isFiniteProductPreserving_strictKanDiagramNerve_iff {C : Type u} [SmallCategory C]
    [HasFiniteProducts C] (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsFiniteProductPreserving (strictKanDiagramNerve F hF) ↔
      ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts F := by
  constructor
  · intro h J _ X
    exact weakEquivalence_of_preserves (A := ULift.{u + 1} J) (Equiv.ulift.{u}.symm)
      (Equiv.ulift.trans Equiv.ulift.{u}.symm) (Discrete.functor fun j ↦ X j.down) h
  · intro h A _ q hq
    obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin A
    exact isLimitDiagram_of_weakEquivalence (J := Fin n) (Equiv.ulift.{u}.symm)
      (a.trans Equiv.ulift.{u}.symm) (fun G ↦ h (Fin n) _) q hq

end

end HigherToposTheory
