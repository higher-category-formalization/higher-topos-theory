module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedEdge

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{u} := Δ[1]
private abbrev P : SSet.{u} := Δ[0]
private abbrev point (i : Fin 2) : P.{u} ⟶ I := stdSimplex.δ i.rev
private abbrev revI : I.{u}.op ⟶ I := (stdSimplex.opIso ⦋1⦌).hom

private theorem atPoint_eq_face (X : SSet.{u}) (i : Fin 2) :
    atPoint X (point i) = IntervalCorrespondence.intervalFace X i := by
  fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp [atPoint, point, IntervalCorrespondence.intervalFace, SSet.comp_const,
      stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]

private theorem rev_point (i : Fin 2) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (point.{u} i) ≫ revI = point i.rev := by
  fin_cases i <;> apply SSet.yonedaEquiv.injective <;>
    apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).injective <;> decide

private theorem decode_vertex {X Y : SSet.{u}} (e : X ⊗ I ⟶ Y) (i : Fin 2) :
    functorSimplicialSetVertexEquiv X Y ((curry e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      IntervalCorrespondence.intervalFace X i ≫ e := by
  let iso := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
  let t := (Iso.refl X ⊗ᵢ iso) ≪≫ ρ_ X
  have ht : t.inv = atPoint X (𝟙 P) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [atPoint_fst]
      have he : t.hom = fst X P := by
        change (Iso.refl X ⊗ᵢ iso).hom ≫ (ρ_ X).hom = fst X P
        rw [CartesianMonoidalCategory.fst_def]
        rfl
      rw [← he, Iso.inv_hom_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : SSet.yonedaEquiv (point.{u} i) = stdSimplex.obj₀Equiv.symm i := by
    fin_cases i <;> apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).injective <;> decide
  change t.inv ≫ uncurry (SSet.yonedaEquiv.symm _) ≫ 𝟙 Y = _
  rw [← hp, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.comp_id,
    uncurry_natural_left, uncurry_curry, ht, atPoint_whisker_assoc, Category.id_comp,
    atPoint_eq_face]

private theorem fullSubcategory_range_of_vertices {X Y : SSet.{u}}
    (B : ObjectProperty Y.HomotopyCategory) (q : X ⟶ Y)
    (h : ∀ x : X _⦋0⦌, B (SSet.HomotopyCategory.mk (q.app _ x))) :
    Subcomplex.range q ≤ fullSubcategory Y B := by
  rintro d _ ⟨s, rfl⟩ v
  have he := ConcreteCategory.congr_hom (q.naturality v.op) s
  change q.app (op ⦋0⦌) (X.map v.op s) = Y.map v.op (q.app d s) at he
  change B (SSet.HomotopyCategory.mk (Y.map v.op (q.app d s)))
  rw [← he]
  exact h _

private theorem makeRightFamily {C D : SSet.{u}} {f₀ f₁ : C ⟶ D} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) (h₀ : IsQuasicategoryLeftAdjoint f₀ g₀)
    (h₁ : IsQuasicategoryLeftAdjoint f₁ g₁) :
    ∃ r : I ⟶ (FunRight D C : SSet).op, rightFamily r = (D ◁ revI) ≫ β.h := by
  let q := curry β.h
  have hq : Subcomplex.range q ≤ FunRight D C := by
    apply fullSubcategory_range_of_vertices
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    change ∃ f, IsQuasicategoryLeftAdjoint f
      (functorSimplicialSetVertexEquiv D C (q.app _ (stdSimplex.obj₀Equiv.symm i)))
    rw [decode_vertex]
    fin_cases i
    · exact ⟨f₁, (show IntervalCorrespondence.intervalFace D 0 ≫ β.h = g₁ from β.h₀).symm ▸ h₁⟩
    · exact ⟨f₀, (show IntervalCorrespondence.intervalFace D 1 ≫ β.h = g₀ from β.h₁).symm ▸ h₀⟩
  let v := Subcomplex.lift q hq
  refine ⟨(stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map v, ?_⟩
  rw [rightFamily, Functor.map_comp, Category.assoc, ← Functor.comp_map,
    opFunctorCompOpFunctorIso.hom.naturality_assoc, Functor.id_map,
    Subcomplex.lift_ι]
  simp only [q, uncurry_natural_left, uncurry_curry]
  have he : opFunctor.map ((stdSimplex.opIso.{u} ⦋1⦌).inv) ≫
      opFunctorCompOpFunctorIso.hom.app _ = revI := by
    apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    apply SSet.yonedaEquiv.injective
    apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide
  rw [← Category.assoc (D ◁ _) (D ◁ _), ← MonoidalCategory.whiskerLeft_comp, he]

private theorem rightAt_mate {C D : SSet.{u}} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) {r : I ⟶ (FunRight D C : SSet).op}
    (hr : rightFamily r = (D ◁ revI) ≫ β.h) (i : Fin 2) :
    rightAt r (point i) = IntervalCorrespondence.intervalFace D i.rev ≫ β.h := by
  rw [rightAt, hr, ← Category.assoc, atPoint_whisker, Category.assoc]
  change atPoint D ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (point i) ≫ revI) ≫ β.h = _
  rw [rev_point, atPoint_eq_face]

private theorem const_whisker (X : SSet.{u}) (i : Fin 2) :
    X ◁ (SSet.const (X := I) (stdSimplex.obj₀Equiv.symm i)) =
      fst X I ≫ IntervalCorrespondence.intervalFace X i := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem family_on_first {C D : SSet.{u}} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) (l : I ⟶ (FunLeft C D : SSet))
    {r : I ⟶ (FunRight D C : SSet).op} (hr : rightFamily r = (D ◁ revI) ≫ β.h) :
    (C ◁ fromFirstIdentity) ≫ composite l r = leftFamily l ≫ g₀ := by
  have hs : fromFirstIdentity.{u} ≫ src I ≫ revI =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← Category.assoc, fromFirstIdentity_projects.1]
    apply SSet.yonedaEquiv.injective
    apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
    decide
  rw [composite, hr, ← Category.assoc _ (D ◁ _) β.h, CartesianMonoidalCategory.lift_whiskerLeft,
    ← Category.assoc (C ◁ _), CartesianMonoidalCategory.comp_lift]
  have e : lift ((C ◁ fromFirstIdentity) ≫ (C ◁ tgt I) ≫ leftFamily l)
      ((C ◁ fromFirstIdentity) ≫ snd C (T I) ≫ src I ≫ revI) =
      leftFamily l ≫ IntervalCorrespondence.intervalFace D 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, fromFirstIdentity_projects.2,
        whiskerLeft_id, Category.id_comp, IntervalCorrespondence.intervalFace,
        Category.comp_id]
    · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, hs,
        IntervalCorrespondence.intervalFace,
        SSet.comp_const]
  simp only [Category.assoc] at e ⊢
  rw [e, Category.assoc]
  exact congrArg (leftFamily l ≫ ·) β.h₁

private theorem family_on_second {C D : SSet.{u}} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) (l : I ⟶ (FunLeft C D : SSet))
    {r : I ⟶ (FunRight D C : SSet).op} (hr : rightFamily r = (D ◁ revI) ≫ β.h) :
    (C ◁ fromSecondIdentity) ≫ composite l r = (leftAt l (point 1) ▷ I) ≫ β.h := by
  have hs : fromSecondIdentity.{u} ≫ src I ≫ revI = 𝟙 _ := by
    rw [← Category.assoc, fromSecondIdentity_projects.1, Iso.inv_hom_id]
  rw [composite, hr, ← Category.assoc _ (D ◁ _) β.h, CartesianMonoidalCategory.lift_whiskerLeft,
    ← Category.assoc (C ◁ _), CartesianMonoidalCategory.comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, fromSecondIdentity_projects.2,
      const_whisker, CartesianMonoidalCategory.whiskerRight_fst, ← atPoint_eq_face,
      leftAt]
  · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc, hs, Category.comp_id,
      CartesianMonoidalCategory.whiskerRight_snd]

private theorem atPoint_fst_inverse (X : SSet.{u}) :
    fst X (T P) ≫ atPoint X twistedPoint = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, atPoint_fst, Category.comp_id, Category.id_comp]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact (SimplexCategory.eq_const_to_zero _).trans
      (SimplexCategory.eq_const_to_zero _).symm

private theorem rightPoint_injective {C D : SSet.{u}} {a b : P ⟶ (FunRight D C : SSet).op}
    (h : rightAt a (𝟙 P) = rightAt b (𝟙 P)) : a = b := by
  have hsec : fst D P.op ≫ atPoint D ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (𝟙 P)) =
      𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, atPoint_fst, Category.comp_id, Category.id_comp]
    · exact (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor).hom_ext _ _
  have hh := congrArg (fst D P.op ≫ ·) h
  change fst D P.op ≫ atPoint D ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (𝟙 P)) ≫
      rightFamily a = fst D P.op ≫ atPoint D ((stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (𝟙 P)) ≫ rightFamily b at hh
  rw [← Category.assoc, hsec, Category.id_comp, ← Category.assoc, hsec, Category.id_comp] at hh
  let ff : SSet.opFunctor.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  apply ff.map_injective
  apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app (FunRight D C : SSet))).1
  apply (cancel_mono (FunRight D C).ι).1
  simpa only [rightFamily, curry_uncurry, Category.assoc] using congrArg curry hh

private theorem pointwiseUnitOfEndpoints {C D : SSet.{u}} [C.Quasicategory]
    (p : Families C D I)
    (h : ∀ i : Fin 2, IsUniversalUnit (leftAt p.left (point i)) (rightAt p.right (point i))
      (p.unit (point i)).h) : p.IsPointwiseUnit := by
  intro a
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv a)
  have ha : a = point i := by
    apply SSet.yonedaEquiv.injective
    rw [← hi]
    fin_cases i <;>
      apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).injective <;> decide
  rw [ha]
  exact h _

private theorem twisted_endpoints :
    (twistedPoint ≫ Tmap (point.{u} 0) = point 0 ≫ fromFirstIdentity) ∧
      (twistedPoint ≫ Tmap (point.{u} 1) = point 0 ≫ fromSecondIdentity) := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> apply SSet.opObjEquiv.injective <;>
    apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective <;> decide

private theorem unit_is_square_side {C D : SSet.{u}} (p : Families C D I)
    {i : Fin 2} {leg : I ⟶ T I}
    (hleg : twistedPoint ≫ Tmap (point i) = point 0 ≫ leg) :
    (p.unit (point i)).h = (IntervalCorrespondence.intervalFace C 0 ▷ I) ≫
      unitSquare p leg := by
  change (atPoint C (twistedPoint ≫ Tmap (point i)) ▷ I) ≫ p.unitFamily.h = _
  rw [hleg, ← atPoint_whisker, comp_whiskerRight, atPoint_eq_face, Category.assoc]
  rfl

/-- Actual degree-one lift over the prescribed left edge, with both paired
vertices fixed. -/
theorem leftEdgeLift {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (l : I ⟶ (FunLeft C D : SSet)) (p : Fin 2 → (Paired C D) _⦋0⦌)
    (hl : ∀ i, point i ≫ l = (p i).val.left) :
    ∃ q : (Paired C D) _⦋1⦌, q.val.left = l ∧
      ∀ i : Fin 2, q.val.restrict (point i) = (p i).val := by
  let f (i : Fin 2) := leftAt l (point i)
  let g (i : Fin 2) := rightAt (p i).val.right (𝟙 P)
  have hf (i : Fin 2) : leftAt (p i).val.left (𝟙 P) = f i := by
    rw [← hl, leftAt_comp, Category.id_comp]
  have hu (i : Fin 2) :
      IsUniversalUnit (f i) (g i) (((p i).val.unit (𝟙 P)).h) := by
    rw [← hf]
    exact (p i).property (𝟙 P)
  choose η hη hηu using hu
  have hadj (i : Fin 2) : IsQuasicategoryLeftAdjoint (f i) (g i) :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η i, hηu i⟩
  let α : Homotopy (f 0) (f 1) :=
    { h := leftFamily l
      h₀ := by
        change IntervalCorrespondence.intervalFace C 0 ≫ leftFamily l = f 0
        dsimp only [f, leftAt]
        rw [atPoint_eq_face]
      h₁ := by
        change IntervalCorrespondence.intervalFace C 1 ≫ leftFamily l = f 1
        dsimp only [f, leftAt]
        rw [atPoint_eq_face]
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }
  obtain ⟨β, γ, U, V, hUinit, hVinit, hUend, hVend, hUtop, hVtop, hUbot, hVbot⟩ :=
    existsRightMateSquares α (η 0) (η 1) (hηu 1)
  obtain ⟨r, hr⟩ := makeRightFamily β (hadj 0) (hadj 1)
  have hgr (i : Fin 2) : rightAt r (point i) = g i := by
    rw [rightAt_mate β hr]
    fin_cases i
    · exact β.h₁
    · exact β.h₀
  have hrPoint (i : Fin 2) : point i ≫ r = (p i).val.right := by
    apply rightPoint_injective
    rw [rightAt_comp, Category.id_comp]
    exact hgr i
  obtain ⟨w, rfl, rfl, hU, hV⟩ := glueMateSquares l r U V (hUend.trans hVend.symm)
    hUbot hVbot (hUtop.trans (family_on_first β l hr).symm)
    (hVtop.trans (family_on_second β l hr).symm)
  have hunit (i : Fin 2) : (w.unit (point i)).h = (η i).h := by
    fin_cases i
    · exact (unit_is_square_side w twisted_endpoints.1).trans
        ((congrArg (IntervalCorrespondence.intervalFace C 0 ▷ I ≫ ·) hU).trans hUinit)
    · exact (unit_is_square_side w twisted_endpoints.2).trans
        ((congrArg (IntervalCorrespondence.intervalFace C 0 ▷ I ≫ ·) hV).trans hVinit)
  have hw : w.IsPointwiseUnit := pointwiseUnitOfEndpoints w (fun i ↦ by
    change IsUniversalUnit (f i) (rightAt _ _) _
    rw [hunit]
    have h : IsUniversalUnit (f i) (g i) (η i).h := ⟨η i, rfl, hηu i⟩
    exact (hgr i).symm ▸ h)
  refine ⟨⟨w, hw⟩, rfl, ?_⟩
  intro i
  apply Families.ext_of_maps
  · exact hl i
  · exact hrPoint i
  · have hh := (Families.unit_restrict_h w (point i) (𝟙 P)).trans
      (by rw [Category.id_comp, hunit, hη])
    have he := congrArg ((fst C (T P) ▷ I) ≫ ·) hh
    change (fst C (T P) ▷ I) ≫
        (atPoint C (twistedPoint ≫ Tmap (𝟙 P)) ▷ I) ≫ _ =
      (fst C (T P) ▷ I) ≫
        (atPoint C (twistedPoint ≫ Tmap (𝟙 P)) ▷ I) ≫ _ at he
    simpa only [Tmap_id, Category.comp_id, ← comp_whiskerRight_assoc,
      atPoint_fst_inverse, id_whiskerRight, Category.id_comp] using he

/-- The genuine left endpoint has the prescribed one-simplex boundary lift. -/
theorem leftBoundaryOne {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] :
    HasLiftingProperty (boundary.{u} 1).ι (leftEndpoint C D) := by
  constructor
  intro a b sq
  let p (i : Fin 2) := SSet.yonedaEquiv (boundary.ι i.rev ≫ a)
  have h (i : Fin 2) : point i ≫ b = (p i).val.left := by
    have hh := congrArg (boundary.ι i.rev ≫ ·) sq.w
    simp only [← Category.assoc, boundary.ι_ι] at hh
    have hh' := (congrArg SSet.yonedaEquiv hh.symm).trans
      (SSet.yonedaEquiv_comp (boundary.ι i.rev ≫ a) (leftEndpoint C D))
    have hh'' := congrArg SSet.yonedaEquiv.symm hh'
    rw [Equiv.symm_apply_apply] at hh''
    exact hh''.trans (leftEndpoint_app_yoneda (p i))
  obtain ⟨q, hq, hqface⟩ := leftEdgeLift b p h
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm q, ?_, ?_⟩
  · apply boundary.hom_ext
    intro j
    rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    have hh := (SSet.yonedaEquiv_naturality (SimplexCategory.δ j)
      (SSet.yonedaEquiv.symm q)).symm
    rw [Equiv.apply_symm_apply] at hh
    refine hh.trans (Subtype.ext ?_)
    change q.val.restrict (stdSimplex.δ j) = (SSet.yonedaEquiv (boundary.ι j ≫ a)).val
    simpa only [p, point, Fin.rev_rev] using hqface j.rev
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hq]
    exact rfl

end

end HigherToposTheory.AdjointFunctorCategories
