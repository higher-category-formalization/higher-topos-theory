module

import HigherToposTheory.Chapter6.GroupoidObjects
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Examples and negative controls for groupoid objects, Čech nerves, and effective groupoids

1. **Positive witness**: in `nerve WalkingArrow`, a constant simplicial object is an effective
   groupoid (hence a groupoid object by HTT Remark 6.1.2.15), witnessed by the constant augmented
   simplicial object (which is a Čech nerve and a geometric realization), and its space of
   geometric realizations is a contractible Kan complex (HTT Remark 6.1.2.13).
2. **Negative control 1 (`IsGroupoidObject ∧ ¬ IsCechNerve`)**: in the nerve of a 3-object
   category with two parallel morphisms `false, true : 0 ⟶ 1` coequalized by `1 ⟶ 2`, the
   augmented simplicial object constant at `1` on `Δᵒᵖ` and `2` at `⦋-1⦌` has a groupoid object
   underlying it, yet is not a Čech nerve because its degree-`≤ 1` square fails to be a pullback.
3. **Negative control 2 (`¬ IsGroupoidObject`)**: the canonical simplicial object
   `N(Δ)ᵒᵖ ⟶ N(Δᵒᵖ)` in `N(Δᵒᵖ)` is not a groupoid object, witnessed by the horn `Λ[2, 0] ↪ Δ[2]`
   and the function `0 ↦ 0, 1 ↦ 2, 2 ↦ 1`, which is monotone on every simplex of `Λ[2, 0]` but
   cannot extend to a monotone map `⦋2⦌ ⟶ ⦋2⦌`.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

namespace GroupoidObjectsExamples

noncomputable section

private theorem nerveMap_comp {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

/-! ### 1. Positive witness in `nerve WalkingArrow` -/

private abbrev WalkingArrow := ULift.{0} (Fin 2)

private def zeroVertex : (nerve WalkingArrow) _⦋0⦌ := nerveVertex (ULift.up (0 : Fin 2))

private def constSimplicial : SimplicialObjectIn (nerve WalkingArrow) :=
  SSet.const zeroVertex

private def constAugmented : AugmentedSimplicialObjectIn (nerve WalkingArrow) :=
  SSet.const zeroVertex

example :
    IsGroupoidObject constSimplicial ∧
    IsCechNerve constAugmented ∧
    IsEffectiveGroupoid constSimplicial ∧
    (SSet.KanComplex (geometricRealizations constSimplicial : SSet.{0}) ∧
      trivialKanFibrations (terminal.from (geometricRealizations constSimplicial : SSet.{0}))) := by
  have hEff : IsEffectiveGroupoid constSimplicial := isEffectiveGroupoid_const zeroVertex
  refine ⟨hEff.isGroupoidObject, isCechNerve_const zeroVertex, hEff, ?_⟩
  rcases hEff with ⟨V, hReal, _⟩
  exact geometricRealizations_contractibleKan ⟨V, hReal⟩

/-! ### 2. Negative control: groupoid object whose augmentation is NOT a Čech nerve -/

/-- Three-object category `0 ⇉ 1 → 2` where the two parallel arrows `false, true : 0 ⟶ 1`
have the same composite `0 ⟶ 2`. -/
private structure BadAugCat : Type where
  val : Fin 3
deriving DecidableEq

private def BadAugCat.Hom (x y : BadAugCat) : Type :=
  match x.val.val, y.val.val with
  | 0, 0 => PUnit
  | 1, 1 => PUnit
  | 2, 2 => PUnit
  | 0, 1 => Bool
  | 1, 2 => PUnit
  | 0, 2 => PUnit
  | _, _ => PEmpty

private instance : SmallCategory BadAugCat where
  Hom := BadAugCat.Hom
  id x := by
    rcases x with ⟨⟨i, hi⟩⟩
    match i, hi with
    | 0, _ => exact PUnit.unit
    | 1, _ => exact PUnit.unit
    | 2, _ => exact PUnit.unit
  comp {x y z} f g := by
    rcases x with ⟨⟨ix, hix⟩⟩; rcases y with ⟨⟨iy, hiy⟩⟩; rcases z with ⟨⟨iz, hiz⟩⟩
    match ix, hix, iy, hiy, iz, hiz with
    | 0, _, 0, _, 0, _ => exact PUnit.unit
    | 0, _, 0, _, 1, _ => exact g
    | 0, _, 0, _, 2, _ => exact PUnit.unit
    | 0, _, 1, _, 1, _ => exact f
    | 0, _, 1, _, 2, _ => exact PUnit.unit
    | 0, _, 2, _, 2, _ => exact PUnit.unit
    | 1, _, 1, _, 1, _ => exact PUnit.unit
    | 1, _, 1, _, 2, _ => exact PUnit.unit
    | 1, _, 2, _, 2, _ => exact PUnit.unit
    | 2, _, 2, _, 2, _ => exact PUnit.unit
    | 0, _, 1, _, 0, _ => exact PEmpty.elim g
    | 0, _, 2, _, 0, _ => exact PEmpty.elim g
    | 0, _, 2, _, 1, _ => exact PEmpty.elim g
    | 1, _, 0, _, _, _ => exact PEmpty.elim f
    | 1, _, 2, _, 0, _ => exact PEmpty.elim g
    | 1, _, 2, _, 1, _ => exact PEmpty.elim g
    | 2, _, 0, _, _, _ => exact PEmpty.elim f
    | 2, _, 1, _, _, _ => exact PEmpty.elim f
  id_comp {x y} f := by
    rcases x with ⟨⟨ix, hix⟩⟩; rcases y with ⟨⟨iy, hiy⟩⟩
    match ix, hix, iy, hiy with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 0, _, 2, _ => rfl
    | 1, _, 1, _ => rfl
    | 1, _, 2, _ => rfl
    | 2, _, 2, _ => rfl
    | 1, _, 0, _ => exact PEmpty.elim f
    | 2, _, 0, _ => exact PEmpty.elim f
    | 2, _, 1, _ => exact PEmpty.elim f
  comp_id {x y} f := by
    rcases x with ⟨⟨ix, hix⟩⟩; rcases y with ⟨⟨iy, hiy⟩⟩
    match ix, hix, iy, hiy with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 0, _, 2, _ => rfl
    | 1, _, 1, _ => rfl
    | 1, _, 2, _ => rfl
    | 2, _, 2, _ => rfl
    | 1, _, 0, _ => exact PEmpty.elim f
    | 2, _, 0, _ => exact PEmpty.elim f
    | 2, _, 1, _ => exact PEmpty.elim f
  assoc {w x y z} f g h := by
    rcases w with ⟨⟨iw, hiw⟩⟩; rcases x with ⟨⟨ix, hix⟩⟩
    rcases y with ⟨⟨iy, hiy⟩⟩; rcases z with ⟨⟨iz, hiz⟩⟩
    match iw, hiw, ix, hix, iy, hiy, iz, hiz with
    | 0, _, 0, _, 0, _, 0, _ => rfl
    | 0, _, 0, _, 0, _, 1, _ => rfl
    | 0, _, 0, _, 0, _, 2, _ => rfl
    | 0, _, 0, _, 1, _, 1, _ => rfl
    | 0, _, 0, _, 1, _, 2, _ => rfl
    | 0, _, 0, _, 2, _, 2, _ => rfl
    | 0, _, 1, _, 1, _, 1, _ => rfl
    | 0, _, 1, _, 1, _, 2, _ => rfl
    | 0, _, 1, _, 2, _, 2, _ => rfl
    | 0, _, 2, _, 2, _, 2, _ => rfl
    | 1, _, 1, _, 1, _, 1, _ => rfl
    | 1, _, 1, _, 1, _, 2, _ => rfl
    | 1, _, 1, _, 2, _, 2, _ => rfl
    | 1, _, 2, _, 2, _, 2, _ => rfl
    | 2, _, 2, _, 2, _, 2, _ => rfl
    | 0, _, 0, _, 1, _, 0, _ => exact PEmpty.elim h
    | 0, _, 0, _, 2, _, 0, _ => exact PEmpty.elim h
    | 0, _, 0, _, 2, _, 1, _ => exact PEmpty.elim h
    | 0, _, 1, _, 0, _, _, _ => exact PEmpty.elim g
    | 0, _, 1, _, 2, _, 0, _ => exact PEmpty.elim h
    | 0, _, 1, _, 2, _, 1, _ => exact PEmpty.elim h
    | 0, _, 2, _, 0, _, _, _ => exact PEmpty.elim g
    | 0, _, 2, _, 1, _, _, _ => exact PEmpty.elim g
    | 1, _, 0, _, _, _, _, _ => exact PEmpty.elim f
    | 1, _, 1, _, 0, _, _, _ => exact PEmpty.elim g
    | 1, _, 1, _, 2, _, 0, _ => exact PEmpty.elim h
    | 1, _, 1, _, 2, _, 1, _ => exact PEmpty.elim h
    | 1, _, 2, _, 0, _, _, _ => exact PEmpty.elim g
    | 1, _, 2, _, 1, _, _, _ => exact PEmpty.elim g
    | 2, _, 0, _, _, _, _, _ => exact PEmpty.elim f
    | 2, _, 1, _, _, _, _, _ => exact PEmpty.elim f
    | 2, _, 2, _, 0, _, _, _ => exact PEmpty.elim g
    | 2, _, 2, _, 1, _, _, _ => exact PEmpty.elim g

private abbrev bad0 : BadAugCat := ⟨0⟩
private abbrev bad1 : BadAugCat := ⟨1⟩
private abbrev bad2 : BadAugCat := ⟨2⟩

/-- Augmented simplicial object in `nerve BadAugCat` sending every `[n]` (`n ≥ 0`) to `1` and
`[-1]` to `2`. -/
private def badAugFunctor : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ ⥤ BadAugCat where
  obj x :=
    match AsSmall.down.obj x.unop with
    | .star => bad2
    | .of _ => bad1
  map {x y} f := by
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    cases x with
    | star =>
      cases y with
      | star => exact PUnit.unit
      | of _ => exact (f.unop.down : PEmpty).elim
    | of _ =>
      cases y with
      | star => exact PUnit.unit
      | of _ => exact PUnit.unit
  map_id x := by
    rcases x with ⟨⟨_ | _⟩⟩ <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩; rcases z with ⟨⟨z⟩⟩
    cases x with
    | star =>
      cases y with
      | star =>
        cases z with
        | star => rfl
        | of _ => exact (g.unop.down : PEmpty).elim
      | of _ => exact (f.unop.down : PEmpty).elim
    | of _ =>
      cases y with
      | star =>
        cases z with
        | star => rfl
        | of _ => exact (g.unop.down : PEmpty).elim
      | of _ =>
        cases z with
        | star => rfl
        | of _ => rfl

private def badAug : AugmentedSimplicialObjectIn (nerve BadAugCat) :=
  nerveMap badAugFunctor

private theorem badAug_forget :
    badAug.forget = SSet.const (nerveVertex bad1) := by
  rw [AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq]
  apply NatTrans.ext; funext ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {i j} _ ↦ ?_)
  rfl

private def badConeFunctor :
    Join (ULift.{0} (Fin 1)) SimplicialObjectRestriction.FaceCospan.{0} ⥤ BadAugCat where
  obj x :=
    match x with
    | .left _ => bad0
    | .right c =>
      match AsSmall.down.obj c with
      | .none => bad2
      | .some _ => bad1
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact PUnit.unit
      | right c =>
        rcases c with ⟨c⟩
        cases c with
        | none => exact PUnit.unit
        | some p =>
          cases p with
          | left => exact (false : bad0 ⟶ bad1)
          | right => exact (true : bad0 ⟶ bad1)
    | right cx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right cy =>
        rcases cx with ⟨cx⟩; rcases cy with ⟨cy⟩
        let f' : WidePullbackShape.Hom cx cy := f.down.down
        cases f' with
        | id =>
          cases cx with
          | none => exact PUnit.unit
          | some _ => exact PUnit.unit
        | term _ => exact PUnit.unit
  map_id x := by
    cases x with
    | left _ => rfl
    | right c => rcases c with ⟨_ | _⟩ <;> rfl
  map_comp {x y z} f g := by
    cases x with
    | left _ =>
      cases y with
      | left _ =>
        cases z with
        | left _ => rfl
        | right c => rcases c with ⟨_ | (_ | _)⟩ <;> rfl
      | right cy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right cz =>
          rcases cy with ⟨cy⟩; rcases cz with ⟨cz⟩
          let g' : WidePullbackShape.Hom cy cz := g.down.down
          cases g' with
          | id =>
            cases cy with
            | none => rfl
            | some p => cases p <;> rfl
          | term _ => rfl
    | right cx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right cy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right cz =>
          rcases cx with ⟨cx⟩; rcases cy with ⟨cy⟩; rcases cz with ⟨cz⟩
          let f' : WidePullbackShape.Hom cx cy := f.down.down
          let g' : WidePullbackShape.Hom cy cz := g.down.down
          cases f' <;> cases g' <;> first | rfl | (cases cx <;> rfl)

private theorem lift_vertex_of_trivialKan {X Y : SSet.{0}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app (op ⦋0⦌) x = y := by
  have hLift : HasLiftingProperty (SSet.boundary.{0} 0).ι f :=
    (trivialKanFibrations_iff f).1 hf 0
  have hEmpty : IsEmpty ((SSet.boundary.{0} 0 : SSet.{0}) _⦋0⦌) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x.val ∈ (⊥ : (Δ[0] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [← SSet.boundary_zero]
      exact x.property
    exact hx
  let botMap : (SSet.boundary.{0} 0 : SSet.{0}) ⟶ X :=
    { app := fun ⟨⟨k⟩⟩ ↦ TypeCat.ofHom fun x ↦
        False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x))
      naturality := fun _ _ _ ↦ by
        ext x
        exact False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map (SimplexCategory.const ⦋0⦌ _ 0).op x)) }
  have hSq : CommSq botMap (SSet.boundary.{0} 0).ι f (SSet.yonedaEquiv.symm y) :=
    ⟨by
      apply NatTrans.ext; funext ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
      exact False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x))⟩
  obtain ⟨⟨l, _, hl⟩⟩ := hLift.sq_hasLift hSq
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]

private def extractBool (σ : (nerve BadAugCat) _⦋1⦌) : Bool :=
  if h : σ.obj 0 = bad0 ∧ σ.obj 1 = bad1 then
    (eqToHom h.1.symm ≫ σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h.2 : bad0 ⟶ bad1)
  else
    false

private theorem extractBool_tri_eq (τ : (nerve BadAugCat) _⦋2⦌)
    (h0 : τ.obj 0 = bad0) (h1 : τ.obj 1 = bad1) (h2 : τ.obj 2 = bad1) :
    extractBool ((nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op τ) =
    extractBool ((nerve BadAugCat).map (SimplexCategory.δ (1 : Fin 3)).op τ) := by
  have h12 : eqToHom h1.symm ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom h2 = 𝟙 bad1 := rfl
  have hComp : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
      τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
      τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
    rw [← τ.map_comp]; rfl
  have hEq : (eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h1 : bad0 ⟶ bad1) =
      (eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom h2 : bad0 ⟶ bad1) := by
    calc
      eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h1
        = eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h1 ≫ 𝟙 bad1 := by
          rw [Category.comp_id]
      _ = eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h1 ≫
            eqToHom h1.symm ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom h2 := by
          rw [← h12]
      _ = eqToHom h0.symm ≫ (τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
            τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) ≫ eqToHom h2 := by
          simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
      _ = eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom h2 := by rw [hComp]
  have hL : extractBool ((nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op τ) =
      (eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h1 : bad0 ⟶ bad1) := by
    unfold extractBool
    exact dite_eq_left (⟨h0, h1⟩ :
      ((nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op τ).obj 0 = bad0 ∧
      ((nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op τ).obj 1 = bad1)
  have hR : extractBool ((nerve BadAugCat).map (SimplexCategory.δ (1 : Fin 3)).op τ) =
      (eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom h2 : bad0 ⟶ bad1) := by
    unfold extractBool
    exact dite_eq_left (⟨h0, h2⟩ :
      ((nerve BadAugCat).map (SimplexCategory.δ (1 : Fin 3)).op τ).obj 0 = bad0 ∧
      ((nerve BadAugCat).map (SimplexCategory.δ (1 : Fin 3)).op τ).obj 1 = bad1)
  rw [hL, hR, hEq]

private def pairToCospan (p : WalkingPair) : WalkingCospan :=
  match p with
  | .left => WalkingCospan.left
  | .right => WalkingCospan.right

set_option backward.isDefEq.respectTransparency false in
example : IsGroupoidObject badAug.forget ∧ ¬ IsCechNerve badAug := by
  refine ⟨by rw [badAug_forget]; exact isGroupoidObject_const (nerveVertex bad1), fun hCech ↦ ?_⟩
  have hLim : IsLimitDiagram (augmentationPullbackSquare badAug) :=
    ((isCechNerve_iff badAug).1 hCech).2
  let p : nerve SimplicialObjectRestriction.FaceCospan.{0} ⟶ nerve BadAugCat :=
    simplicialJoinInr (Δ[0] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ≫
      augmentationPullbackSquare badAug
  have hp : p = nerveMap (augmentationCospanFunctor.{0} ⋙ badAugFunctor) := by
    dsimp only [p, augmentationPullbackSquare, badAug]
    rw [← Category.assoc, augmentationPullbackSquareIndex_inr, nerveMap_comp]
  let c : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨augmentationPullbackSquare badAug, rfl⟩
  have hTriv : trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p)) :=
    (isInfinityLimit_iff_trivialKanFibrations p c).1 hLim
  -- Build the cone `badCone` from `bad0` with legs `false` and `true` into `bad1`.
  let eJoin : simplicialJoin (Δ[0] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ≅
      nerve (Join (ULift.{0} (Fin 1)) SimplicialObjectRestriction.FaceCospan.{0}) :=
    simplicialJoinBifunctor.mapIso
      ((stdSimplex.isoNerve.{0} 0).prod (Iso.refl (nerve SimplicialObjectRestriction.FaceCospan.{0}))) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
  let badCone : simplicialJoin (Δ[0] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ⟶
      nerve BadAugCat :=
    eJoin.hom ≫ nerveMap badConeFunctor
  have hBadCone_inr : simplicialJoinInr (Δ[0] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ≫
      badCone = p := by
    rw [hp]
    dsimp only [badCone, eJoin]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 0).hom ×ₘ 𝟙 _)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv) ≫ nerveMap badConeFunctor = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.nerveJoinIso_inr, nerveMap_comp]
    congr 1
    refine CategoryTheory.Functor.ext (fun c ↦ ?_) (fun {c₁ c₂} f ↦ ?_)
    · rcases c with ⟨_ | (_ | _)⟩ <;> rfl
    · rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩
      let f' : WidePullbackShape.Hom c₁ c₂ := f.down
      cases f' with
      | id => cases c₁ <;> rfl
      | term _ => rfl
  let v : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨badCone, hBadCone_inr⟩
  -- Lift `v` along the trivial Kan fibration `(C_{/p})_{/c} ⟶ C_{/p}` to obtain an edge `v → c`.
  obtain ⟨w, hw⟩ := lift_vertex_of_trivialKan hTriv v
  let e : (Δ[1] : SSet.{0}) ⟶ simplicialOvercategory p :=
    (simplicialJoinStdIso.{0} 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.const c) w).val
  have he0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm v := by
    have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
      exact congrArg SSet.stdSimplex.map (by ext i; fin_cases i; rfl)
    dsimp only [e]
    rw [← Category.assoc, h0]
    have hProj : simplicialJoinInl (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫
        (simplicialOvercategoryVertexEquiv (SSet.const c) w).val =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) w) := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hProj, hw]
  have he1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm c := by
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
      exact congrArg SSet.stdSimplex.map (by ext i; fin_cases i; rfl)
    dsimp only [e]
    rw [← Category.assoc, h1, (simplicialOvercategoryVertexEquiv (SSet.const c) w).property]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  -- Unpack `e` as a map `E : Δ[1] ⋆ N(FaceCospan) ⟶ nerve BadAugCat`.
  let E : simplicialJoin (Δ[1] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ⟶
      nerve BadAugCat :=
    (simplicialOvercategoryHomEquiv p Δ[1] e).val
  have hE0 : simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ E = badCone := by
    have hNat := simplicialOvercategoryHomEquiv_naturality p (SSet.stdSimplex.δ (1 : Fin 2)) e
    rw [he0] at hNat
    have hv : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm v)).val = badCone := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [v]; rw [Equiv.apply_symm_apply]
    exact hNat.symm.trans hv
  have hE1 : simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ E =
      augmentationPullbackSquare badAug := by
    have hNat := simplicialOvercategoryHomEquiv_naturality p (SSet.stdSimplex.δ (0 : Fin 2)) e
    rw [he1] at hNat
    have hc : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val =
        augmentationPullbackSquare badAug := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [c]; rw [Equiv.apply_symm_apply]
    exact hNat.symm.trans hc
  -- Transport `E` to `nerve (Join (ULift (Fin 2)) FaceCospan) ⟶ nerve BadAugCat` and read the two
  -- 2-simplices `(0, 1, left)` and `(0, 1, right)`.
  let e1 : simplicialJoin (Δ[1] : SSet.{0}) (nerve SimplicialObjectRestriction.FaceCospan.{0}) ≅
      nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0}) :=
    simplicialJoinBifunctor.mapIso
      ((stdSimplex.isoNerve.{0} 1).prod (Iso.refl (nerve SimplicialObjectRestriction.FaceCospan.{0}))) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
  let Φ : nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0}) ⟶
      nerve BadAugCat := e1.inv ≫ E
  let : Quiver.IsThin SimplicialObjectRestriction.FaceCospan.{0} :=
    fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))
  let : Quiver.IsThin (Join (ULift.{0} (Fin 1)) SimplicialObjectRestriction.FaceCospan.{0}) := by
    intro x y
    cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  let : Quiver.IsThin (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0}) := by
    intro x y
    cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  let mkTri (pair : WalkingPair) :
      (nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0})) _⦋2⦌ :=
    ComposableArrows.mk₂
      (X₀ := Join.left (ULift.up (0 : Fin 2)))
      (X₁ := Join.left (ULift.up (1 : Fin 2)))
      (X₂ := Join.right (AsSmall.up.obj (pairToCospan pair)))
      ((Join.inclLeft _ _).map (homOfLE (show (ULift.up (0 : Fin 2) : ULift.{0} (Fin 2)) ≤ ULift.up (1 : Fin 2) by decide)))
      (Join.edge (ULift.up (1 : Fin 2)) (AsSmall.up.obj (pairToCospan pair)))
  let δ1J : Join (ULift.{0} (Fin 1)) SimplicialObjectRestriction.FaceCospan.{0} ⥤
      Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0} :=
    { obj := fun x ↦ match x with
        | .left _ => .left (ULift.up 0)
        | .right c => .right c
      map := fun {x y} f ↦ by
        cases x with
        | left _ =>
          cases y with
          | left _ => exact 𝟙 _
          | right c => exact Join.edge (ULift.up 0) c
        | right cx =>
          cases y with
          | left _ => exact (f : PEmpty).elim
          | right cy => exact (Join.inclRight _ _).map f.down
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x with
        | left _ =>
          cases y with
          | left _ =>
            cases z with
            | left _ => rfl
            | right _ => rfl
          | right _ =>
            cases z with
            | left _ => exact (g : PEmpty).elim
            | right _ => rfl
        | right _ =>
          cases y with
          | left _ => exact (f : PEmpty).elim
          | right _ =>
            cases z with
            | left _ => exact (g : PEmpty).elim
            | right _ => exact (Join.inclRight _ _).map_comp _ _ }
  have hSquare : eJoin.hom ≫ nerveMap δ1J =
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom := by
    apply (cancel_epi eJoin.inv).1
    rw [Iso.inv_hom_id_assoc]
    apply NatTrans.ext; funext ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hVert : ∀ vt : (nerve (Join (ULift.{0} (Fin 1)) SimplicialObjectRestriction.FaceCospan.{0})) _⦋0⦌,
        (nerveMap δ1J).app (op ⦋0⦌) vt =
          (eJoin.inv ≫ simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
            e1.hom).app (op ⦋0⦌) vt := by
      intro vt
      have hvt : vt = nerveVertex (vt.obj 0) :=
        CategoryTheory.Functor.ext (fun k ↦ by rw [Fin.eq_zero k]; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rcases h0 : vt.obj 0 with p0 | c0
      · have hp0 : p0 = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
        subst hp0
        have hInl0 : simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫ eJoin.hom =
            SSet.const (nerveVertex (Join.left (ULift.up (0 : Fin 1)))) := by
          dsimp only [eJoin]; rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 0).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
            LeanFormalizations.Quasicategories.nerveJoinIso_inl]
          have hPt : (stdSimplex.isoNerve.{0} 0).hom = SSet.const (nerveVertex (ULift.up (0 : Fin 1))) := by
            apply (cancel_mono (stdSimplex.isoNerve.{0} 0).inv).1
            exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hPt, SSet.const_comp]; rfl
        have hInl1 : simplicialJoinInl (Δ[1] : SSet.{0}) _ ≫ e1.hom =
            (stdSimplex.isoNerve.{0} 1).hom ≫ nerveMap (Join.inclLeft _ _) := by
          dsimp only [e1]; rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 1).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
            LeanFormalizations.Quasicategories.nerveJoinIso_inl]
        let u₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
        have hv' : vt = (simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫ eJoin.hom).app (op ⦋0⦌) u₀ := by
          rw [hInl0, hvt, h0]; rfl
        have hInvV : eJoin.inv.app (op ⦋0⦌) vt = (simplicialJoinInl (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) u₀ := by
          rw [hv']
          exact ConcreteCategory.congr_hom (NatTrans.congr_app eJoin.hom_inv_id (op ⦋0⦌))
            ((simplicialJoinInl (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) u₀)
        have hCompL : simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫
            simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom =
            SSet.stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.isoNerve.{0} 1).hom ≫ nerveMap (Join.inclLeft _ _) := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hInl1]
        change _ = (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).app (op ⦋0⦌)
            (eJoin.inv.app (op ⦋0⦌) vt)
        rw [hInvV]
        have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hCompL (op ⦋0⦌)) u₀
        change (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).app (op ⦋0⦌)
            ((simplicialJoinInl (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) u₀) = _ at hA
        rw [hA, hvt, h0]
        refine CategoryTheory.Functor.ext (fun k ↦ by rw [Fin.eq_zero k]; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      · have hInr0 : simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ eJoin.hom = nerveMap (Join.inclRight _ _) := by
          dsimp only [eJoin]; rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 0).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
            LeanFormalizations.Quasicategories.nerveJoinIso_inr]
        have hInr1 : simplicialJoinInr (Δ[1] : SSet.{0}) _ ≫ e1.hom = nerveMap (Join.inclRight _ _) := by
          dsimp only [e1]; rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 1).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
            LeanFormalizations.Quasicategories.nerveJoinIso_inr]
        have hv' : vt = (simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ eJoin.hom).app (op ⦋0⦌) (nerveVertex c0) := by
          rw [hInr0, hvt, h0]; rfl
        have hInvV : eJoin.inv.app (op ⦋0⦌) vt = (simplicialJoinInr (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) (nerveVertex c0) := by
          rw [hv']
          exact ConcreteCategory.congr_hom (NatTrans.congr_app eJoin.hom_inv_id (op ⦋0⦌))
            ((simplicialJoinInr (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) (nerveVertex c0))
        have hCompR : simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫
            simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom =
            nerveMap (Join.inclRight _ _) := by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hInr1]
        change _ = (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).app (op ⦋0⦌)
            (eJoin.inv.app (op ⦋0⦌) vt)
        rw [hInvV]
        have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hCompR (op ⦋0⦌)) (nerveVertex c0)
        change (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{0}) _).app (op ⦋0⦌) (nerveVertex c0)) = _ at hA
        rw [hA, hvt, h0]
        refine CategoryTheory.Functor.ext (fun k ↦ by rw [Fin.eq_zero k]; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hNat1 := ConcreteCategory.congr_hom ((nerveMap δ1J).naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) σ
    have hNat2 := ConcreteCategory.congr_hom
      ((eJoin.inv ≫ simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).naturality
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) σ
    have hEq0 := hVert ((nerve _).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ)
    exact congrArg (fun f : ComposableArrows _ 0 ↦ f.obj 0) (hNat1.symm.trans (hEq0.trans hNat2))
  have hΦ0 : nerveMap δ1J ≫ Φ = nerveMap badConeFunctor := by
    apply (cancel_epi eJoin.hom).1
    dsimp only [Φ]
    rw [← Category.assoc, hSquare, Category.assoc, Iso.hom_inv_id_assoc, hE0]
  have hFace1Eq (pair : WalkingPair) :
      (nerve BadAugCat).map (SimplexCategory.δ (1 : Fin 3)).op (Φ.app (op ⦋2⦌) (mkTri pair)) =
        (nerveMap badConeFunctor).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (AsSmall.up.obj (pairToCospan pair)))) := by
    have hEdgeEq : (nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0})).map
        (SimplexCategory.δ (1 : Fin 3)).op (mkTri pair) =
        (nerveMap δ1J).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (AsSmall.up.obj (pairToCospan pair)))) := by
      refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hNat := ConcreteCategory.congr_hom (Φ.naturality (SimplexCategory.δ (1 : Fin 3)).op) (mkTri pair)
    rw [← ConcreteCategory.comp_apply, ← hNat, ConcreteCategory.comp_apply, hEdgeEq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ0 (op ⦋1⦌)) _
  have hObj0 (pair : WalkingPair) : (Φ.app (op ⦋2⦌) (mkTri pair)).obj 0 = bad0 :=
    congrArg (fun a : ComposableArrows BadAugCat 1 ↦ a.obj 0) (hFace1Eq pair)
  have hObj2 (pair : WalkingPair) : (Φ.app (op ⦋2⦌) (mkTri pair)).obj 2 = bad1 := by
    cases pair <;> exact congrArg (fun a : ComposableArrows BadAugCat 1 ↦ a.obj 1) (hFace1Eq _)
  have hObj1 (pair : WalkingPair) : (Φ.app (op ⦋2⦌) (mkTri pair)).obj 1 = bad1 := by
    have hInl1 : simplicialJoinInl (Δ[1] : SSet.{0}) _ ≫ e1.hom =
        (stdSimplex.isoNerve.{0} 1).hom ≫ nerveMap (Join.inclLeft _ _) := by
      dsimp only [e1]; rw [Iso.trans_hom, ← Category.assoc]
      change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 1).hom ×ₘ 𝟙 _)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
        LeanFormalizations.Quasicategories.nerveJoinIso_inl]
    have hV1 : (nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0})).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op (mkTri pair) =
        (simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0) := by
      have hComp : simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom =
          SSet.stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.isoNerve.{0} 1).hom ≫ nerveMap (Join.inclLeft _ _) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hInl1]
      rw [hComp]
      refine CategoryTheory.Functor.ext (fun k ↦ by rw [Fin.eq_zero k]; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hNat := ConcreteCategory.congr_hom (Φ.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op) (mkTri pair)
    have hEval : (simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ e1.hom) ≫ Φ =
        SSet.const (nerveVertex bad1) := by
      dsimp only [Φ]
      rw [Category.assoc (simplicialJoinInl _ _), Category.assoc (simplicialJoinBifunctor.map _),
        Iso.hom_inv_id_assoc, hE1, augmentationPullbackSquare, ← Category.assoc,
        augmentationPullbackSquareIndex_inl, SSet.const_comp]
      rfl
    have hEq0 : (nerve BadAugCat).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op (Φ.app (op ⦋2⦌) (mkTri pair)) =
        nerveVertex bad1 := by
      rw [← ConcreteCategory.comp_apply, ← hNat, ConcreteCategory.comp_apply, hV1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hEval (op ⦋0⦌)) _
    exact congrArg (fun a : ComposableArrows BadAugCat 0 ↦ a.obj 0) hEq0
  have hCommonEdge :
      (nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0})).map
        (SimplexCategory.δ (2 : Fin 3)).op (mkTri .left) =
      (nerve (Join (ULift.{0} (Fin 2)) SimplicialObjectRestriction.FaceCospan.{0})).map
        (SimplexCategory.δ (2 : Fin 3)).op (mkTri .right) := by
    refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hSame01 :
      (nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op (Φ.app (op ⦋2⦌) (mkTri .left)) =
      (nerve BadAugCat).map (SimplexCategory.δ (2 : Fin 3)).op (Φ.app (op ⦋2⦌) (mkTri .right)) := by
    have hN1 := ConcreteCategory.congr_hom (Φ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (mkTri .left)
    have hN2 := ConcreteCategory.congr_hom (Φ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (mkTri .right)
    rw [← ConcreteCategory.comp_apply, ← hN1, ← ConcreteCategory.comp_apply, ← hN2,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hCommonEdge]
  have hLeft := extractBool_tri_eq (Φ.app (op ⦋2⦌) (mkTri .left)) (hObj0 .left) (hObj1 .left) (hObj2 .left)
  have hRight := extractBool_tri_eq (Φ.app (op ⦋2⦌) (mkTri .right)) (hObj0 .right) (hObj1 .right) (hObj2 .right)
  rw [hFace1Eq .left] at hLeft
  rw [hFace1Eq .right] at hRight
  have hFalseEqTrue : false = true := hLeft.symm.trans ((congrArg extractBool hSame01).trans hRight)
  exact Bool.noConfusion hFalseEqTrue

/-! ### 3. Negative control: simplicial object in `N(Δᵒᵖ)` that is NOT a groupoid object -/

/-- The map `0 ↦ 0, 1 ↦ 2, 2 ↦ 1` on `Fin 3`, which is monotone on every simplex of `Λ[2, 0]`
but not monotone on `Δ[2]`. -/
private abbrev horn20 : (Δ[2] : SSet.{0}).Subcomplex := SSet.horn 2 0

private def swap12 (i : Fin 3) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private theorem swap12_mono_on_horn {k : ℕ} (σ : (horn20 : SSet.{0}) _⦋k⦌) :
    Monotone (fun i : Fin (k + 1) ↦ swap12 ((SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom i)) := by
  have hMem : σ.val ∈ (SSet.horn.{0} 2 0).obj (op ⦋k⦌) := σ.property
  rw [SSet.horn_eq_iSup] at hMem
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hMem
  rcases hMem with ⟨⟨j, hj⟩, hFace⟩
  have hAvoid : ∀ i : Fin (k + 1), (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom i ≠ j := by
    intro i hi
    have hIn : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom i ∈ ({j}ᶜ : Finset (Fin 3)) :=
      (SSet.stdSimplex.mem_face_iff ({j}ᶜ : Finset (Fin 3)) _).1 hFace i
    exact (Finset.mem_compl.1 hIn) (Finset.mem_singleton.2 hi)
  intro a b hab
  have hle : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom a ≤
      (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom b :=
    (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom.monotone hab
  have ha := hAvoid a
  have hb := hAvoid b
  have hj0 : j ≠ 0 := by simpa using hj
  fin_cases j
  · exact absurd rfl hj0
  · generalize hx : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom a = x at ha hle ⊢
    generalize hy : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom b = y at hb hle ⊢
    fin_cases x <;> fin_cases y <;> simp_all [swap12]
  · generalize hx : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom a = x at ha hle ⊢
    generalize hy : (SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋k⦌) σ)).toOrderHom b = y at hb hle ⊢
    fin_cases x <;> fin_cases y <;> simp_all [swap12]

private def hornSwapHom (σ : CategoryOfSimplices (horn20 : SSet.{0})) :
    ⦋σ.dim⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ swap12 ((SSet.stdSimplex.objEquiv (horn20.ι.app _ (SSet.yonedaEquiv σ.simplex))).toOrderHom i),
    swap12_mono_on_horn (SSet.yonedaEquiv σ.simplex)⟩

private def hornCoconeFunctor :
    Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn20 : SSet.{0}))ᵒᵖ ⥤
      (AsSmall.{0} SimplexCategory)ᵒᵖ where
  obj x :=
    match x with
    | .left _ => op (AsSmall.up.obj ⦋2⦌)
    | .right σ => op (AsSmall.up.obj ⦋σ.unop.dim⦌)
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact 𝟙 _
      | right σ => exact (AsSmall.up.map (hornSwapHom σ.unop)).op
    | right σx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right σy => exact ((SimplicialObjectRestriction.ordinalProjection (horn20 : SSet.{0})).map f.down.unop).op
  map_id x := by
    cases x with
    | left _ => rfl
    | right σ =>
      change ((SimplicialObjectRestriction.ordinalProjection (horn20 : SSet.{0})).map (𝟙 σ.unop)).op = 𝟙 _
      rw [CategoryTheory.Functor.map_id]; rfl
  map_comp {x y z} f g := by
    cases x with
    | left _ =>
      cases y with
      | left _ =>
        cases z with
        | left _ => simp
        | right _ => simp
      | right σy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right σz =>
          apply Quiver.Hom.unop_inj
          change AsSmall.up.map (hornSwapHom σz.unop) =
            AsSmall.up.map (((CategoryOfSimplices.toComma (horn20 : SSet.{0})).map g.down.unop).left ≫
              hornSwapHom σy.unop)
          congr 1
          ext i
          have hw := CategoryOfSimplices.w g.down.unop
          have hStep : SSet.stdSimplex.map ((CategoryOfSimplices.toComma (horn20 : SSet.{0})).map g.down.unop).left ≫
              (σy.unop.simplex ≫ horn20.ι) = σz.unop.simplex ≫ horn20.ι := by
            rw [CategoryOfSimplices.stdSimplex_map_toComma_map_left, ← Category.assoc, hw]
          have hCompEq : ((CategoryOfSimplices.toComma (horn20 : SSet.{0})).map g.down.unop).left ≫
              SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (σy.unop.simplex ≫ horn20.ι)) =
              SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (σz.unop.simplex ≫ horn20.ι)) := by
            apply SSet.stdSimplex.fullyFaithful.map_injective
            rw [Functor.map_comp]
            have hId (a : ℕ) (φ : (Δ[a] : SSet.{0}) ⟶ Δ[2]) :
                SSet.stdSimplex.map (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)) = φ := by
              apply SSet.yonedaEquiv.injective
              apply SSet.stdSimplex.objEquiv.injective
              change 𝟙 ⦋a⦌ ≫ SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ) =
                SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)
              exact Category.id_comp _
            rw [hId, hId]
            exact hStep
          have hEv := congrArg (fun f ↦ f.toOrderHom i) hCompEq
          exact congrArg (fun x : Fin 3 ↦ (swap12 x).val) hEv.symm
    | right σx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right σy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right σz =>
          change ((SimplicialObjectRestriction.ordinalProjection (horn20 : SSet.{0})).map (g.down.unop ≫ f.down.unop)).op = _
          rw [CategoryTheory.Functor.map_comp]; rfl

private def canonicalSimplicialObject :
    SimplicialObjectIn (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ) :=
  (nerveOpIso (AsSmall.{0} SimplexCategory)).inv

set_option backward.isDefEq.respectTransparency false in
example : ¬ IsGroupoidObject canonicalSimplicialObject := by
  intro hGpd
  have hTriv : trivialKanFibrations
      (SimplicialObjectRestriction.restrict canonicalSimplicialObject horn20.ι) :=
    (isGroupoidObject_iff_horn_trivialKan canonicalSimplicialObject).1 hGpd 0 0
  let pH := SimplicialObjectRestriction.diagram canonicalSimplicialObject (horn20 : SSet.{0})
  let pD := SimplicialObjectRestriction.diagram canonicalSimplicialObject (Δ[2] : SSet.{0})
  let eH : simplicialJoin (Δ[0] : SSet.{0}) (SimplicialObjectRestriction.index.obj (horn20 : SSet.{0})) ≅
      nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn20 : SSet.{0}))ᵒᵖ) :=
    simplicialJoinBifunctor.mapIso
      ((stdSimplex.isoNerve.{0} 0).prod (nerveOpIso (CategoryOfSimplices (horn20 : SSet.{0}))).symm) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
  let eD : simplicialJoin (Δ[0] : SSet.{0}) (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ≅
      nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) :=
    simplicialJoinBifunctor.mapIso
      ((stdSimplex.isoNerve.{0} 0).prod (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).symm) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
  let hornCone : simplicialJoin (Δ[0] : SSet.{0}) (SimplicialObjectRestriction.index.obj (horn20 : SSet.{0})) ⟶
      nerve (AsSmall.{0} SimplexCategory)ᵒᵖ :=
    eH.hom ≫ nerveMap hornCoconeFunctor
  have hHornCone_inr : simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ hornCone = pH := by
    dsimp only [hornCone, eH, pH, SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
      canonicalSimplicialObject]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 0).hom ×ₘ
        (nerveOpIso (CategoryOfSimplices (horn20 : SSet.{0}))).inv)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv) ≫ nerveMap hornCoconeFunctor = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      Category.assoc (nerveOpIso _).inv,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.nerveJoinIso_inr, nerveMap_comp]
    have hNatInv : SSet.opFunctor.map (nerveMap (SimplicialObjectRestriction.ordinalProjection (horn20 : SSet.{0}))) ≫
        (nerveOpIso (AsSmall.{0} SimplexCategory)).inv =
        (nerveOpIso (CategoryOfSimplices (horn20 : SSet.{0}))).inv ≫
        nerveMap (SimplicialObjectRestriction.ordinalProjection (horn20 : SSet.{0})).op := by
      rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
    rw [hNatInv]
    rfl
  let v : (simplicialOvercategory pH) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv pH).symm ⟨hornCone, hHornCone_inr⟩
  obtain ⟨w, hw⟩ := lift_vertex_of_trivialKan hTriv v
  let W : simplicialJoin (Δ[0] : SSet.{0}) (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ⟶
      nerve (AsSmall.{0} SimplexCategory)ᵒᵖ :=
    (simplicialOvercategoryVertexEquiv pD w).val
  have hW_restrict : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn20.ι) ≫ W =
      hornCone := by
    have hEq := congrArg (fun c ↦ (simplicialOvercategoryVertexEquiv pH c).val) hw
    dsimp only [v] at hEq
    rw [Equiv.apply_symm_apply] at hEq
    have hRestr : (simplicialOvercategoryVertexEquiv pH
        ((SimplicialObjectRestriction.restrict canonicalSimplicialObject horn20.ι).app (op ⦋0⦌) w)).val =
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn20.ι) ≫ W := by
      have hY : SSet.yonedaEquiv.symm
          ((SimplicialObjectRestriction.restrict canonicalSimplicialObject horn20.ι).app (op ⦋0⦌) w) =
          SSet.yonedaEquiv.symm w ≫
            SimplicialObjectRestriction.restrict canonicalSimplicialObject horn20.ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [simplicialOvercategoryVertexEquiv_apply_val, hY]
      dsimp only [W]
      rw [simplicialOvercategoryVertexEquiv_apply_val]
      exact simplicialOvercategoryHomEquiv_restrict
        (SimplicialObjectRestriction.index.map horn20.ι)
        (SimplicialObjectRestriction.diagram_natural canonicalSimplicialObject horn20.ι)
        (SSet.yonedaEquiv.symm w)
    exact hRestr.symm.trans hEq
  let Ψ : nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) ⟶
      nerve (AsSmall.{0} SimplexCategory)ᵒᵖ :=
    eD.inv ≫ W
  let jIncl : Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn20 : SSet.{0}))ᵒᵖ ⥤
      Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ :=
    Join.mapPair (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn20.ι).op
  have hInclSq : eH.hom ≫ nerveMap jIncl =
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn20.ι) ≫ eD.hom := by
    have hNatNerve : SimplicialObjectRestriction.index.map horn20.ι ≫
        (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv =
        (nerveOpIso (CategoryOfSimplices (horn20 : SSet.{0}))).inv ≫
        nerveMap (CategoryOfSimplices.map horn20.ι).op := by
      change SSet.opFunctor.map (nerveMap (CategoryOfSimplices.map horn20.ι)) ≫ _ = _
      rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
    dsimp only [eH, eD]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc]
    have hJoinNat : simplicialJoinBifunctor.map
        (𝟙 (nerve (ULift.{0} (Fin 1))) ×ₘ nerveMap (CategoryOfSimplices.map horn20.ι).op) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv =
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv ≫ nerveMap jIncl := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hNat := LeanFormalizations.Quasicategories.nerveJoinIso_naturality
        (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn20.ι).op
      change _ = (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
        nerveMap (Join.mapPair (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn20.ι).op) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso _ _).hom
      rw [hNat, Iso.inv_hom_id_assoc]
      change simplicialJoinBifunctor.map _ = simplicialJoinBifunctor.map _
      congr 1
    rw [← hJoinNat, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    exact Prod.ext (by simp) (by simpa using hNatNerve.symm)
  have hΨ_horn : nerveMap jIncl ≫ Ψ = nerveMap hornCoconeFunctor := by
    apply (cancel_epi eH.hom).1
    dsimp only [Ψ]
    rw [← Category.assoc, hInclSq, Category.assoc, Iso.hom_inv_id_assoc, hW_restrict]
  let topSimp : CategoryOfSimplices (Δ[2] : SSet.{0}) := CategoryOfSimplices.mk (𝟙 (Δ[2] : SSet.{0}))
  let vtxSimp (j : Fin 3) : CategoryOfSimplices (Δ[2] : SSet.{0}) :=
    CategoryOfSimplices.mk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j))
  let vtxToTop (j : Fin 3) : vtxSimp j ⟶ topSimp :=
    CategoryOfSimplices.homMk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)) (Category.comp_id _)
  let tri (j : Fin 3) : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)) _⦋2⦌ :=
    ComposableArrows.mk₂
      (X₀ := Join.left (ULift.up (0 : Fin 1)))
      (X₁ := Join.right (op topSimp))
      (X₂ := Join.right (op (vtxSimp j)))
      (Join.edge (ULift.up (0 : Fin 1)) (op topSimp))
      ((Join.inclRight _ _).map (vtxToTop j).op)
  have hvtxMem (j : Fin 3) :
      Subcomplex.range (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) : (Δ[0] : SSet.{0}) ⟶ Δ[2]) ≤
        horn20 := by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    dsimp only [horn20]
    rw [SSet.horn_eq_iSup]
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    fin_cases j
    · refine ⟨⟨1, by decide⟩, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]; intro _
      change (0 : Fin 3) ∈ ({(1 : Fin 3)}ᶜ : Finset (Fin 3)); decide
    · refine ⟨⟨2, by decide⟩, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]; intro _
      change (1 : Fin 3) ∈ ({(2 : Fin 3)}ᶜ : Finset (Fin 3)); decide
    · refine ⟨⟨1, by decide⟩, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]; intro _
      change (2 : Fin 3) ∈ ({(1 : Fin 3)}ᶜ : Finset (Fin 3)); decide
  let vtxHorn (j : Fin 3) : CategoryOfSimplices (horn20 : SSet.{0}) :=
    CategoryOfSimplices.mk (horn20.lift
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)) (hvtxMem j))
  have hvtxIncl (j : Fin 3) :
      (CategoryOfSimplices.map horn20.ι).obj (vtxHorn j) = vtxSimp j :=
    congrArg CategoryOfSimplices.mk (Subcomplex.lift_ι _ (hvtxMem j))
  have hEdge02 (j : Fin 3) :
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (1 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri j)) =
        (nerveMap hornCoconeFunctor).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (op (vtxHorn j)))) := by
    have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
        (SimplexCategory.δ (1 : Fin 3)).op (tri j) =
        (nerveMap jIncl).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (op (vtxHorn j)))) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {a b} f ↦ ?_)
      · fin_cases i
        · rfl
        · exact congrArg (fun x ↦ Join.right (Opposite.op x)) (hvtxIncl j).symm
      · fin_cases a <;> fin_cases b
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
        · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
          subst hf
          exact Subsingleton.elim (α := Join.left _ ⟶ Join.right _) _ _
        · exact absurd (leOfHom f) (by decide)
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
    have hNat := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (1 : Fin 3)).op) (tri j)
    change (Ψ.app (op ⦋1⦌)) ((nerve _).map (SimplexCategory.δ (1 : Fin 3)).op (tri j)) =
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (1 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri j)) at hNat
    rw [← hNat, hPre]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΨ_horn (op ⦋1⦌)) _
  have hΨ_inr : nerveMap (Join.inclRight (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) ≫ Ψ =
      nerveMap (SimplicialObjectRestriction.ordinalProjection (Δ[2] : SSet.{0})).op := by
    have hInr : simplicialJoinInr (Δ[0] : SSet.{0}) (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ≫
        eD.hom =
        (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv ≫
        nerveMap (Join.inclRight (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) := by
      dsimp only [eD]; rw [Iso.trans_hom, ← Category.assoc]
      change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{0} 0).hom ×ₘ
          (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
        LeanFormalizations.Quasicategories.nerveJoinIso_inr]
    apply (cancel_epi (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv).1
    rw [← Category.assoc, ← hInr, Category.assoc]
    dsimp only [Ψ]
    rw [Iso.hom_inv_id_assoc, (simplicialOvercategoryVertexEquiv pD w).property]
    dsimp only [pD, SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
      canonicalSimplicialObject]
    rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  have hEdge12 (j : Fin 3) :
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (0 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri j)) =
        (nerveMap (SimplicialObjectRestriction.ordinalProjection (Δ[2] : SSet.{0})).op).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (vtxToTop j).op) := by
    have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
        (SimplexCategory.δ (0 : Fin 3)).op (tri j) =
        (nerveMap (Join.inclRight _ _)).app (op ⦋1⦌) (ComposableArrows.mk₁ (vtxToTop j).op) := by
      refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {a b} f ↦ ?_)
      fin_cases a <;> fin_cases b
      · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
      · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf; rfl
      · exact absurd (leOfHom f) (by decide)
      · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
    have hNat := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (0 : Fin 3)).op) (tri j)
    change (Ψ.app (op ⦋1⦌)) ((nerve _).map (SimplexCategory.δ (0 : Fin 3)).op (tri j)) =
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (0 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri j)) at hNat
    rw [← hNat, hPre]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΨ_inr (op ⦋1⦌)) _
  have hSame01 :
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 1)) =
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 2)) := by
    have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
        (SimplexCategory.δ (2 : Fin 3)).op (tri 1) =
        (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
        (SimplexCategory.δ (2 : Fin 3)).op (tri 2) := by
      refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {a b} f ↦ ?_)
      fin_cases a <;> fin_cases b
      · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
      · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
        subst hf
        exact Subsingleton.elim (α := Join.left _ ⟶ Join.right _) _ _
      · exact absurd (leOfHom f) (by decide)
      · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
    have hNat1 := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (tri 1)
    have hNat2 := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (tri 2)
    change (Ψ.app (op ⦋1⦌)) ((nerve _).map (SimplexCategory.δ (2 : Fin 3)).op (tri 1)) =
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 1)) at hNat1
    change (Ψ.app (op ⦋1⦌)) ((nerve _).map (SimplexCategory.δ (2 : Fin 3)).op (tri 2)) =
      (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 2)) at hNat2
    rw [← hNat1, ← hNat2, hPre]
  have hObj0 (j : Fin 3) : (Ψ.app (op ⦋2⦌) (tri j)).obj 0 = op (AsSmall.up.obj ⦋2⦌) :=
    congrArg (fun a : ComposableArrows (AsSmall.{0} SimplexCategory)ᵒᵖ 1 ↦ a.obj 0) (hEdge02 j)
  have hObj1 (j : Fin 3) : (Ψ.app (op ⦋2⦌) (tri j)).obj 1 = op (AsSmall.up.obj ⦋2⦌) :=
    congrArg (fun a : ComposableArrows (AsSmall.{0} SimplexCategory)ᵒᵖ 1 ↦ a.obj 0) (hEdge12 j)
  have hObj2 (j : Fin 3) : (Ψ.app (op ⦋2⦌) (tri j)).obj 2 = op (AsSmall.up.obj ⦋0⦌) :=
    congrArg (fun a : ComposableArrows (AsSmall.{0} SimplexCategory)ᵒᵖ 1 ↦ a.obj 1) (hEdge02 j)
  let hOf (j : Fin 3) : ⦋2⦌ ⟶ ⦋2⦌ :=
    AsSmall.down.map (eqToHom (hObj0 j).symm ≫
      (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom (hObj1 j)).unop
  have hEq12 : hOf 1 = hOf 2 := by
    dsimp only [hOf]
    have hMapEq : ∀ (a b : ComposableArrows (AsSmall.{0} SimplexCategory)ᵒᵖ 1), a = b →
        ∀ (ha0 : a.obj 0 = op (AsSmall.up.obj ⦋2⦌)) (ha1 : a.obj 1 = op (AsSmall.up.obj ⦋2⦌))
          (hb0 : b.obj 0 = op (AsSmall.up.obj ⦋2⦌)) (hb1 : b.obj 1 = op (AsSmall.up.obj ⦋2⦌)),
        eqToHom ha0.symm ≫ a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom ha1 =
        eqToHom hb0.symm ≫ b.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb1 := by
      rintro a _ rfl _ _ _ _; rfl
    exact congrArg (fun f ↦ AsSmall.down.map f.unop)
      (hMapEq _ _ hSame01 (hObj0 1) (hObj1 1) (hObj0 2) (hObj1 2))
  have hEvalH (j : Fin 3) : (hOf j).toOrderHom j = swap12 j := by
    have hComp : (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
      rw [← (Ψ.app (op ⦋2⦌) (tri j)).map_comp]; rfl
    have hExtract (a b : ComposableArrows (AsSmall.{0} SimplexCategory)ᵒᵖ 1) (hab : a = b)
        {X Y : (AsSmall.{0} SimplexCategory)ᵒᵖ} (ha0 : a.obj 0 = X) (ha1 : a.obj 1 = Y)
        (hb0 : b.obj 0 = X) (hb1 : b.obj 1 = Y) :
        eqToHom ha0.symm ≫ a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom ha1 =
        eqToHom hb0.symm ≫ b.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb1 := by
      subst hab; rfl
    have h02 : eqToHom (hObj0 j).symm ≫ (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom (hObj2 j) =
        (AsSmall.up.map (hornSwapHom (vtxHorn j))).op := by
      exact hExtract _ _ (hEdge02 j) (hObj0 j) (hObj2 j) rfl rfl
    have h12 : eqToHom (hObj1 j).symm ≫ (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom (hObj2 j) =
        (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op := by
      have hRaw := hExtract _ _ (hEdge12 j) (hObj1 j) (hObj2 j) rfl rfl
      have hOrd : (SimplicialObjectRestriction.ordinalProjection (Δ[2] : SSet.{0})).map (vtxToTop j) =
          AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) := by
        change AsSmall.up.map ((CategoryOfSimplices.toComma (Δ[2] : SSet.{0})).map (vtxToTop j)).left = _
        congr 1
      exact hRaw.trans (congrArg Quiver.Hom.op hOrd)
    have hOpComp :
        (eqToHom (hObj0 j).symm ≫ (Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom (hObj1 j)) ≫
          (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op =
        (AsSmall.up.map (hornSwapHom (vtxHorn j))).op := by
      rw [← h12, ← h02]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc ((Ψ.app (op ⦋2⦌) (tri j)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1))), hComp]
    have hSimpComp : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ hOf j = hornSwapHom (vtxHorn j) := by
      have h := congrArg (fun f : Opposite.op (AsSmall.up.obj ⦋2⦌) ⟶ Opposite.op (AsSmall.up.obj ⦋0⦌) ↦
        AsSmall.down.map f.unop) hOpComp
      rw [unop_comp, Functor.map_comp] at h
      exact h
    have hAt0 := congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom 0) hSimpComp
    have hRHS : (hornSwapHom (vtxHorn j)).toOrderHom 0 = swap12 j := by
      change swap12 ((SSet.stdSimplex.objEquiv (horn20.ι.app (op ⦋0⦌)
        (SSet.yonedaEquiv (vtxHorn j).simplex))).toOrderHom 0) = swap12 j
      rw [← SSet.yonedaEquiv_comp]
      change swap12 ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
        (horn20.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)) (hvtxMem j) ≫
          horn20.ι))).toOrderHom 0) = swap12 j
      rw [Subcomplex.lift_ι]
      rfl
    exact hAt0.trans hRHS
  have h1 : (hOf 1).toOrderHom 1 = 2 := hEvalH 1
  have h2 : (hOf 1).toOrderHom 2 = 1 := by rw [hEq12]; exact hEvalH 2
  have hMono : (hOf 1).toOrderHom 1 ≤ (hOf 1).toOrderHom 2 :=
    (hOf 1).toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)
  rw [h1, h2] at hMono
  exact absurd hMono (by decide)

end

end GroupoidObjectsExamples
