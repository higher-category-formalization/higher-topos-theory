module

import HigherToposTheory.Chapter1.InjectiveDiagramCofiberedRestriction
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
Over the ordered category `0 ⟶ 1`, the category of elements has one point
over `0` and two sheets over `1`. The nonidentity base arrow takes the
point to the second sheet. Restriction along this projection preserves
the two-to-one discrete Kan fibration of constant diagrams.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open IsCofiberedInSets
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private def stages (n : ℕ) : Type :=
  match n with
  | 0 => PUnit
  | _ + 1 => Fin 2

private def transitions (n : ℕ) : stages n ⟶ stages (n + 1) :=
  match n with
  | 0 => ↾fun _ ↦ (1 : Fin 2)
  | _ + 1 => 𝟙 _

private abbrev P : Fin 2 ⥤ Type :=
  (show Monotone (Fin.val : Fin 2 → ℕ) from fun _ _ h ↦ h).functor ⋙
    Functor.ofSequence transitions

private abbrev projection := Functor.Elements.π P

private theorem elements_cofibered {C : Type} [SmallCategory C] (F : C ⥤ Type) :
    IsCofiberedInSets (Functor.Elements.π F) := by
  intro x d f
  refine ⟨{ default := ⟨⟨F.elementsMk d (F.map f x.val), rfl⟩, ⟨f, rfl⟩, by simp⟩
            uniq := ?_ }⟩
  rintro ⟨⟨⟨y⟩, h⟩, ⟨a, ha⟩, w⟩
  change _ = d at h
  change a ≫ eqToHom h = f at w
  subst d
  simp only [eqToHom_refl, Category.comp_id] at w
  subst a
  rename_i c
  change x.obj ⟶ c at f
  change F.map f x.val = y at ha
  subst y
  rfl

private theorem cofibered : IsCofiberedInSets projection := elements_cofibered P

private abbrev edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev start : P.Elements := P.elementsMk 0 PUnit.unit
private abbrev chosen : P.Elements := P.elementsMk 1 (1 : Fin 2)
private abbrev other : P.Elements := P.elementsMk 1 (0 : Fin 2)
private abbrev startFiber : CofiberedObjectFiber projection 0 := ⟨start, rfl⟩
private abbrev chosenFiber : CofiberedObjectFiber projection 1 := ⟨chosen, rfl⟩
private abbrev transition : start ⟶ chosen := ⟨edge, rfl⟩

private theorem actual_lift :
    cofibered.lift edge startFiber = ⟨chosenFiber, transition, by simp⟩ :=
  cofibered.lift_eq _ _ _

example : projection.map transition = edge ∧ IsEmpty (start ⟶ other) := by
  refine ⟨rfl, ⟨fun f ↦ ?_⟩⟩
  have hf : f.hom = edge := Subsingleton.elim _ _
  have h := f.map_val
  rw [hf] at h
  exact (by decide : (1 : Fin 2) ≠ 0) h

private abbrev diagram : P.Elements ⥤ Type := projection ⋙ P

example :
    Sigma.ι (fiberValues projection diagram 0) startFiber ≫
        (cofibered.extension.obj diagram).map edge =
      diagram.map transition ≫ Sigma.ι (fiberValues projection diagram 1) chosenFiber := by
  rw [extension_obj_map_ι, actual_lift]

private local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev sheets : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev collapse : sheets ⟶ point := SSet.const PUnit.unit
private abbrev p := (Functor.const (Fin 2)).map collapse

private abbrev toLast (j : Fin 2) : j ⟶ 1 :=
  homOfLE (show j ≤ 1 from Fin.le_last j)

private theorem p_injectiveFibration : injectiveFibrations (Fin 2) SSet.{0} p := by
  apply (injectiveFibrations_iff _).2
  intro X Y i hi hw
  refine ⟨fun {a b} sq ↦ ?_⟩
  let : Fibration collapse := SSet.fibration_of_const _
  let : Cofibration (i.app 1) := (injectiveCofibrations_iff i).1 hi 1
  let : WeakEquivalence (i.app 1) := (diagramWeakEquivalences_iff i).1 hw 1
  let sq₁ : CommSq (a.app 1) (i.app 1) collapse (b.app 1) := sq.map ((evaluation _ _).obj 1)
  let l : Y ⟶ (Functor.const (Fin 2)).obj sheets :=
    { app := fun j ↦ Y.map (toLast j) ≫ sq₁.lift
      naturality := by
        intro j k f
        change Y.map f ≫ Y.map (toLast k) ≫ sq₁.lift =
          (Y.map (toLast j) ≫ sq₁.lift) ≫ 𝟙 _
        rw [← Functor.map_comp_assoc, Category.comp_id,
          Subsingleton.elim (f ≫ toLast k) (toLast j)] }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply NatTrans.ext
    funext j
    change i.app j ≫ Y.map (toLast j) ≫ sq₁.lift = a.app j
    rw [← i.naturality_assoc, sq₁.fac_left, a.naturality]
    exact Category.comp_id _
  · apply NatTrans.ext
    funext j
    change (Y.map (toLast j) ≫ sq₁.lift) ≫ collapse = b.app j
    rw [Category.assoc, sq₁.fac_right, b.naturality]
    exact Category.comp_id _

example : injectiveFibrations P.Elements SSet.{0} ((restriction projection SSet.{0}).map p) ∧
    ¬ Mono (((restriction projection SSet.{0}).map p).app start) := by
  refine ⟨cofibered.injectiveFibrations_restriction p p_injectiveFibration, ?_⟩
  change ¬ Mono collapse
  intro h
  let v₀ : (Δ[0] : SSet.{0}) ⟶ sheets := SSet.const (0 : Fin 2)
  let v₁ : (Δ[0] : SSet.{0}) ⟶ sheets := SSet.const (1 : Fin 2)
  have he : v₀ = v₁ := (cancel_mono collapse).1 (by simp [v₀, v₁, collapse])
  have h' := congrArg (fun g ↦ SSet.yonedaEquiv g) he
  exact (by decide : (0 : Fin 2) ≠ 1) (by simpa only [v₀, v₁, SSet.yonedaEquiv_const] using h')
