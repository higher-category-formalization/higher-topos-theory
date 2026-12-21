module

import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.LeftKanExtensionAdjunction

noncomputable section

private abbrev A := (Δ[1] : SSet.{1})
private abbrev B := (Δ[0] : SSet.{1})
private abbrev D := coherentIso.{1}
private abbrev δ : A ⟶ B := stdSimplex.isTerminalObj₀.from A
private abbrev S := (ihom A).obj D
private abbrev v₀ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v₁ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def factor : MapFactorizationData innerAnodyneExtensions innerFibrations
    (LeftExtensionCylinder.projection δ) :=
  MorphismProperty.factorizationData _ _ _

private abbrev Q := factor.Z
private abbrev p := factor.p
private abbrev k := factor.i
private abbrev source : A ⟶ Q := LeftExtensionCylinder.sourceIn δ ≫ k
private abbrev target : B ⟶ Q := LeftExtensionCylinder.targetIn δ ≫ k

private theorem source_vertices_injective : Function.Injective (source.app (op ⦋0⦌)) := by
  let : Mono k := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ factor.hi)
  let h := (isPullback_cylinder_source δ).mono_fst_of_mono
    (stdSimplex.isTerminalObj₀.mono_from zeroEndpoint.{1})
  let : Mono (LeftExtensionCylinder.sourceIn δ) := h
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app source).1 inferInstance _)

private noncomputable def labels (x : (Q ⊗ S) _⦋0⦌) : WalkingIso.{1} := by
  classical
  exact nerveEquiv ((ihom.ev A).app D |>.app (op ⦋0⦌)
    ((if h : ∃ a, source.app (op ⦋0⦌) a = x.1 then h.choose else v₀), x.2))

private def family : Q ⊗ S ⟶ D := (coherentIso.homEquivVertices _).symm labels

private theorem family_source : (source ▷ S) ≫ family = (ihom.ev A).app D := by
  classical
  apply (coherentIso.homEquivVertices _).injective
  funext x
  rw [coherentIso.homEquivVertices_comp_apply, family, Equiv.apply_symm_apply]
  let ev := ((ihom.ev A).app D).app (op ⦋0⦌)
  change nerveEquiv (ev ((if h : ∃ a, source.app (op ⦋0⦌) a = source.app (op ⦋0⦌) x.1
    then h.choose else v₀), x.2)) = nerveEquiv (ev x)
  have h : ∃ a, source.app (op ⦋0⦌) a = source.app (op ⦋0⦌) x.1 := ⟨x.1, rfl⟩
  have ht : h.choose = x.1 := source_vertices_injective h.choose_spec
  rw [dite_eq_left h, ht]
  cases x
  rfl

private theorem allKan (F : Q ⟶ D) : IsLeftKanFromZeroFiber p F := by
  let : D.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  apply (isLeftKanFromZeroFiber_iff_pointwise p F).2
  refine ⟨rfl, terminalIsTerminal.hom_ext _ _, ?_⟩
  intro x
  rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
  apply isRelativeColimitDiagram_of_trivialKanFibrations
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact coherentIso.rlp_terminal_from

private def selectedFamily : S ⟶ zeroFiberLeftKanDiagrams p D :=
  Subcomplex.lift (curry family) (range_le_fullSubcategory_of_vertices _ _ (fun _ ↦ allKan _))

private theorem section_restriction : selectedFamily ≫ diagramRestriction p D k = 𝟙 S := by
  unfold diagramRestriction cylinderFamily
  have h : selectedFamily ≫ (fullSubcategory _ (zeroFiberLeftKanObjects p D)).ι = curry family :=
    Subcomplex.lift_ι _ _
  simp only [Category.assoc]
  rw [← Category.assoc selectedFamily, h, ← NatTrans.comp_app, ← pre_map, curry_pre_app,
    family_source]
  exact (curry_uncurry (𝟙 S))

private theorem labels_target (b : B _⦋0⦌) (s : S _⦋0⦌) :
    labels ((target ▷ S).app (op ⦋0⦌) (b, s)) =
      nerveEquiv (((ihom.ev A).app D).app (op ⦋0⦌) (v₀, s)) := by
  classical
  have h : ¬ ∃ a, source.app (op ⦋0⦌) a = target.app (op ⦋0⦌) b := by
    rintro ⟨a, ha⟩
    have h₀ : source ≫ p = SSet.const v₀ := by
      rw [Category.assoc, factor.fac, LeftExtensionCylinder.sourceIn_projection]
    have h₁ : target ≫ p = SSet.const v₁ := by
      rw [Category.assoc, factor.fac, LeftExtensionCylinder.targetIn_projection]
    have he := congrArg (fun x ↦ p.app (op ⦋0⦌) x) ha
    have he₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) a
    have he₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) b
    exact (by decide : (0 : Fin 2) ≠ 1)
      (stdSimplex.obj₀Equiv.symm.injective (he₀.symm.trans (he.trans he₁)))
  exact congrArg nerveEquiv (congrArg (fun a ↦ ((ihom.ev A).app D).app (op ⦋0⦌) (a, s))
    (dite_eq_right h))

private abbrev left : S ⟶ (ihom B).obj D :=
  (selectedFamily ≫ cylinderFamily p D k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D

private def moving : D ⟶ S := curry (snd A D)

private theorem moving_left : moving ≫ left = curry (snd B D) := by
  have h : selectedFamily ≫ (fullSubcategory _ (zeroFiberLeftKanObjects p D)).ι = curry family :=
    Subcomplex.lift_ι _ _
  unfold left cylinderFamily
  simp only [Category.assoc]
  rw [← Category.assoc selectedFamily, h, ← NatTrans.comp_app, ← pre_map, curry_pre_app,
    ← curry_natural_left]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_curry]
  apply (coherentIso.homEquivVertices _).injective
  funext x
  rw [← Category.assoc, coherentIso.homEquivVertices_comp_apply, family, Equiv.apply_symm_apply]
  change labels ((target ▷ S).app (op ⦋0⦌) (x.1, moving.app (op ⦋0⦌) x.2)) =
    nerveEquiv x.2
  rw [labels_target]
  exact congrArg (fun f : A ⊗ D ⟶ D ↦ nerveEquiv (f.app (op ⦋0⦌) (v₀, x.2)))
    (whiskerLeft_curry_ihom_ev_app A D (snd A D))

/-- The collapse of the walking arrow is nonmonic. Its actual left Kan extension
family into the walking isomorphism moves both parameter vertices at time one. -/
private theorem walkingArrowCollapse :
    IsQuasicategoryLeftAdjoint left ((pre δ).app D) ∧ ¬ Mono δ ∧
      (moving ≫ left).app (op ⦋0⦌) coherentIso.x₀ ≠
        (moving ≫ left).app (op ⦋0⦌) coherentIso.x₁ := by
  let : A.Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration p := ⟨factor.hp⟩
  let : Q.Quasicategory := quasicategory_of_innerFibration p
  let : D.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  refine ⟨leftKanExtension_isLeftAdjoint factor.hi factor.fac selectedFamily section_restriction, ?_, ?_⟩
  · intro h
    have hi := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app δ).1 h (op ⦋0⦌))
    apply (by decide : (0 : Fin 2) ≠ 1)
    exact stdSimplex.obj₀Equiv.symm.injective (hi (by rfl : δ.app _ v₀ = δ.app _ v₁))
  · rw [moving_left]
    intro h
    have hx := congrArg (fun v ↦ ((ihom.ev B).app D).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, v)) h
    have h' (x : D _⦋0⦌) :=
      congrArg (fun f : B ⊗ D ⟶ D ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, x))
        (whiskerLeft_curry_ihom_ev_app B D (snd B D))
    exact (by decide : WalkingIso.zero.{1} ≠ WalkingIso.one.{1})
      (congrArg nerveEquiv ((h' _).symm.trans (hx.trans (h' _))))

end

end HigherToposTheory.Examples.LeftKanExtensionAdjunction
