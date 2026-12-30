module

import HigherToposTheory.Chapter2.InftyCorrespondences
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter2.JoyalBergnerComparison

/-!
# Examples for HTT Remark 2.3.1.4 (`InftyCorrespondences`)

1. **Non-discrete round-trip & Hom-functor identification**: for the non-discrete ∞-categories
   `C = Δ[1]` and `D = Δ[1]`, the product correspondence `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` round-trips under
   `correspondenceEquivSpacesFunctor` and `correspondenceEquivFunctorIsoClasses`, and via
   `correspondenceToSpacesFunctor_exists_mappingSpace_weakEquiv` its assigned spaces functor
   `F : (Δ[1]ᵒᵖ × Δ[1]) ⟶ S` matches the Hom functor `Hom_{Δ[1]}(-, -)` on every pair of vertices:
   `F(i, j)` is weakly contractible whenever `i ≤ j` and empty when `(i, j) = (1, 0)`.
2. **Separation of non-equivalent correspondences `Δ[0]` to `Δ[0]`**: the correspondence with empty
   mixed mapping space (`nerve (Discrete (Fin 2)) ⟶ Δ[1]`) and the correspondence with contractible
   mixed mapping space (`𝟙 Δ[1] : Δ[1] ⟶ Δ[1]`) are not `SimplicialCorrespondence.Equivalent` and
   map to distinct elements of `SpacesFunctorClass Δ[0] Δ[0]`.
3. **Marking-sensitivity regression test**: two correspondences from `nerve (Discrete Bool)` to
   `nerve (Discrete PUnit)` sharing the **exact same** total space and projection `M ⟶ Δ[1]`
   (with a unique mixed arrow `true → *` and no mixed arrow `false → *`) whose
   `sourceIdentification`s differ by swapping `Bool` are **not** `SimplicialCorrespondence.Equivalent`
   and map to **distinct** elements of `SpacesFunctorClass`.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.InftyCorrespondences

/-- The 3-object poset `{leftFalse, leftTrue}` (over `0`) and `{rightPt}` (over `1`) with a
unique non-identity morphism `leftTrue ⟶ rightPt` and no morphism `leftFalse ⟶ rightPt`. -/
private inductive AsymmetricPoset : Type where
  | leftFalse
  | leftTrue
  | rightPt
  deriving DecidableEq

private def AsymmetricPoset.le (a b : AsymmetricPoset) : Prop :=
  match a, b with
  | .leftFalse, .leftFalse => True
  | .leftTrue, .leftTrue => True
  | .rightPt, .rightPt => True
  | .leftTrue, .rightPt => True
  | _, _ => False

private def AsymmetricPoset.isLeftTrue (a : AsymmetricPoset) : Bool :=
  match a with
  | .leftTrue => true
  | _ => false

private instance : PartialOrder AsymmetricPoset where
  le := AsymmetricPoset.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [AsymmetricPoset.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [AsymmetricPoset.le]

noncomputable section

private abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private theorem vertex_eq_of_areHomotopic_nerve_discrete {K : SSet.{0}} {α : Type}
    {f g : K ⟶ nerve (Discrete α)} (h : AreHomotopic f g) (x : K _⦋0⦌) :
    (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0 := by
  have : (SSet.coherentIso.{0}).KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let γ : (Δ[1] : SSet.{0}) ⟶ SSet.coherentIso.{0} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hγ₀ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ γ =
      SSet.const SSet.coherentIso.x₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact SSet.coherentIso.hom.src_eq
  have hγ₁ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ γ =
      SSet.const SSet.coherentIso.x₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact SSet.coherentIso.hom.tgt_eq
  let edge : (Δ[1] : SSet.{0}) ⟶ nerve (Discrete α) :=
    lift (SSet.const x) γ ≫ H
  let c : ComposableArrows (Discrete α) 1 := SSet.yonedaEquiv edge
  have hhom : c.obj 0 = c.obj 1 :=
    Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
  have h0 : c.obj 0 = (f.app (op ⦋0⦌) x).obj 0 := by
    have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ edge =
        SSet.const x ≫ f := by
      rw [← Category.assoc, ← h₀, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp [hγ₀, SSet.comp_const]
    have hval := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ nerve (Discrete α) ↦
      (SSet.yonedaEquiv k).obj 0) hδ1
    have hlhs : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edge)).obj 0 = c.obj 0 := by
      have hnat := ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
      exact congrArg (fun a : ComposableArrows (Discrete α) 0 ↦ a.obj 0) hnat
    have hrhs : (SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{0}) ⟶ K) ≫ f)).obj 0 =
        (f.app (op ⦋0⦌) x).obj 0 := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hlhs.symm.trans (hval.trans hrhs)
  have h1 : c.obj 1 = (g.app (op ⦋0⦌) x).obj 0 := by
    have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ edge =
        SSet.const x ≫ g := by
      rw [← Category.assoc, ← h₁, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp [hγ₁, SSet.comp_const]
    have hval := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ nerve (Discrete α) ↦
      (SSet.yonedaEquiv k).obj 0) hδ0
    have hlhs : (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edge)).obj 0 = c.obj 1 := by
      have hnat := ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
      exact congrArg (fun a : ComposableArrows (Discrete α) 0 ↦ a.obj 0) hnat
    have hrhs : (SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{0}) ⟶ K) ≫ g)).obj 0 =
        (g.app (op ⦋0⦌) x).obj 0 := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hlhs.symm.trans (hval.trans hrhs)
  exact h0.symm.trans (hhom.trans h1)

/-! ### Example 1: Non-discrete correspondence `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` round-trip -/

private def prodFiberIso (i : Fin 2) :
    (Δ[1] : SSet.{0}) ≅ correspondenceFiber (snd (Δ[1] : SSet.{0}) Δ[1]) i where
  hom := pullback.lift (lift (𝟙 _) (SSet.const (vtx i))) (stdSimplex.isTerminalObj₀.from _)
    (by simp [SSet.comp_const])
  inv := pullback.fst _ _ ≫ fst _ _
  hom_inv_id := by simp [← Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, lift_snd, Category.assoc, pullback.condition, SSet.comp_const]
        simp [vtx, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def nonDiscreteCorrespondence :
    SimplicialCorrespondence (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) where
  total := (Δ[1] : SSet.{0}) ⊗ Δ[1]
  total_quasicategory := by
    refine ⟨fun _ _ σ₀ h0 hn ↦ ?_⟩
    obtain ⟨σ₁, h₁⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ fst _ _)
    obtain ⟨σ₂, h₂⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ snd _ _)
    refine ⟨lift σ₁ σ₂, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, h₁]
    · rw [Category.assoc, lift_snd, h₂]
  projection := snd _ _
  sourceIdentification := (prodFiberIso 0).hom
  sourceEquivalence := .of_isIso _
  targetIdentification := (prodFiberIso 1).hom
  targetEquivalence := .of_isIso _

/-- Round-trip of a non-discrete correspondence (`Δ[1]` to `Δ[1]`) under HTT Remark 2.3.1.4. -/
example :
    (correspondenceEquivSpacesFunctor (Δ[1] : SSet.{0}) Δ[1]).symm
      (correspondenceEquivSpacesFunctor (Δ[1] : SSet.{0}) Δ[1]
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) nonDiscreteCorrespondence)) =
      Quotient.mk (SimplicialCorrespondence.setoid _ _) nonDiscreteCorrespondence :=
  (correspondenceEquivSpacesFunctor (Δ[1] : SSet.{0}) Δ[1]).symm_apply_apply _

/-- Round-trip through homotopy-category isomorphism classes (`hFun(Cᵒᵖ × D, S)`). -/
example :
    (correspondenceEquivFunctorIsoClasses (Δ[1] : SSet.{0}) Δ[1]).symm
      (correspondenceEquivFunctorIsoClasses (Δ[1] : SSet.{0}) Δ[1]
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) nonDiscreteCorrespondence)) =
      Quotient.mk (SimplicialCorrespondence.setoid _ _) nonDiscreteCorrespondence :=
  (correspondenceEquivFunctorIsoClasses (Δ[1] : SSet.{0}) Δ[1]).symm_apply_apply _

private theorem stdSimplex1_obj_eq (i : Fin 2) :
    ((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj
      (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i))) = ⟨ULift.up i⟩ := by
  have h := coherentRealizationObjectsIso_stdSimplex.{0} ⦋1⦌
    (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i))
  have hinv : coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{0})
      (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i)) = vtx i :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app coherentRealizationObjectsIso.inv_hom_id (Δ[1] : SSet.{0}))
      (vtx i)
  have heq : vtx i = SSet.stdSimplex.objEquiv.{0}.symm
      (SimplexCategory.const ⦋0⦌ ⦋1⦌
        (((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj
          (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i))).as.down)) :=
    hinv.symm.trans h
  have h0 : i = (((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj
      (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i))).as.down) :=
    congrArg (fun s : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv s).toOrderHom 0) heq
  cases hobj : ((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj
      (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i))) with
  | mk as =>
    cases as with
    | up a =>
      rw [hobj] at h0
      change i = a at h0
      subst h0
      rfl

private theorem coherentRealization_stdSimplex1_hom_contractible {i j : Fin 2} (h : i ≤ j) :
    let xi : coherentRealization.obj (Δ[1] : SSet.{0}) :=
      coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i)
    let xj : coherentRealization.obj (Δ[1] : SSet.{0}) :=
      coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx j)
    IsWeaklyContractible (xi ⟶[SSet.{0}] xj) := by
  intro xi xj
  let e := coherentRealizationStdSimplexIso.{0}.app ⦋1⦌
  have : IsIso (e.hom.map xi xj) := EndpointChain.homMap_isIso e xi xj
  let p0 : SimplicialThickening.Path (ULift.up i) (ULift.up j) :=
    { I := {ULift.up i, ULift.up j}
      left := Set.mem_insert _ _
      right := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      left_le := fun x hx ↦ by
        rcases hx with rfl | hx
        · exact le_rfl
        · rw [Set.mem_singleton_iff.mp hx]; exact h
      le_right := fun x hx ↦ by
        rcases hx with rfl | hx
        · exact h
        · rw [Set.mem_singleton_iff.mp hx] }
  have : Subsingleton (SimplicialThickening.Path (ULift.up i) (ULift.up j)) := by
    refine ⟨fun p q ↦ SimplicialThickening.Path.ext (Set.ext fun x ↦ ?_)⟩
    constructor <;> intro hx
    · have h1 : i ≤ x.down := p.left_le x hx
      have h2 : x.down ≤ j := p.le_right x hx
      have hcases : x.down = i ∨ x.down = j := by omega
      rcases hcases with hxi | hxj
      · have hx' : x = ULift.up i := ULift.ext hxi; rw [hx']; exact q.left
      · have hx' : x = ULift.up j := ULift.ext hxj; rw [hx']; exact q.right
    · have h1 : i ≤ x.down := q.left_le x hx
      have h2 : x.down ≤ j := q.le_right x hx
      have hcases : x.down = i ∨ x.down = j := by omega
      rcases hcases with hxi | hxj
      · have hx' : x = ULift.up i := ULift.ext hxi; rw [hx']; exact p.left
      · have hx' : x = ULift.up j := ULift.ext hxj; rw [hx']; exact p.right
  have hterm : IsTerminal (nerve (SimplicialThickening.Path (ULift.up i) (ULift.up j))) :=
    IsTerminal.ofUniqueHom
      (fun X ↦
        { app := fun n ↦ ↾fun _ ↦ { obj := fun _ ↦ p0, map := fun _ ↦ 𝟙 _ }
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro _
            exact ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _)
              (fun _ _ ↦ Subsingleton.elim _ _) })
      (fun X f ↦ by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
        exact ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ ↦ Subsingleton.elim _ _))
  have : IsIso (stdSimplex.isTerminalObj₀.from
      (nerve (SimplicialThickening.Path (ULift.up i) (ULift.up j)))) :=
    isIso_of_isTerminal hterm stdSimplex.isTerminalObj₀ _
  have hwe_path : IsWeaklyContractible (nerve (SimplicialThickening.Path (ULift.up i) (ULift.up j))) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  let hcast : (e.hom.obj xi ⟶[SSet.{0}] e.hom.obj xj) =
      nerve (SimplicialThickening.Path (ULift.up i) (ULift.up j)) :=
    congrArg₂ (fun a b : SimplicialThickening (ULift.{0} (Fin 2)) ↦ (a ⟶[SSet.{0}] b))
      (stdSimplex1_obj_eq i) (stdSimplex1_obj_eq j)
  have hwe : simplicialGeometricWeakEquivalences (e.hom.map xi xj ≫ eqToHom hcast) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hwe).2 hwe_path

private theorem coherentRealization_stdSimplex1_hom_empty :
    let x1 : coherentRealization.obj (Δ[1] : SSet.{0}) :=
      coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 1)
    let x0 : coherentRealization.obj (Δ[1] : SSet.{0}) :=
      coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 0)
    IsEmpty ((x1 ⟶[SSet.{0}] x0) _⦋0⦌) := by
  intro x1 x0
  let e := coherentRealizationStdSimplexIso.{0}.app ⦋1⦌
  let hcast : (e.hom.obj x1 ⟶[SSet.{0}] e.hom.obj x0) =
      nerve (SimplicialThickening.Path (ULift.up (1 : Fin 2)) (ULift.up (0 : Fin 2))) :=
    congrArg₂ (fun a b : SimplicialThickening (ULift.{0} (Fin 2)) ↦ (a ⟶[SSet.{0}] b))
      (stdSimplex1_obj_eq 1) (stdSimplex1_obj_eq 0)
  refine ⟨fun z ↦ ?_⟩
  let p : SimplicialThickening.Path (ULift.up (1 : Fin 2)) (ULift.up (0 : Fin 2)) :=
    ((e.hom.map x1 x0 ≫ eqToHom hcast).app (op ⦋0⦌) z).obj 0
  have hle : (1 : Fin 2) ≤ 0 := p.left_le (ULift.up 0) p.right
  exact absurd hle (by decide)

private theorem isEmpty_of_simplicialGeometricWeakEquivalences {X Y : SSet.{0}} {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) (hX : IsEmpty (X _⦋0⦌)) :
    IsEmpty (Y _⦋0⦌) := by
  refine ⟨fun y ↦ ?_⟩
  have hbij : Function.Bijective (mapπ₀ f) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components f hf)
  obtain ⟨a, _⟩ := hbij.2 (π₀.mk y)
  induction a using π₀.rec with
  | mk x => exact hX.false x

private theorem isEmpty_of_map_to_empty {X Y : SSet.{0}} (f : X ⟶ Y) (hY : IsEmpty (Y _⦋0⦌)) :
    IsEmpty (X _⦋0⦌) :=
  ⟨fun x ↦ hY.false (f.app (op ⦋0⦌) x)⟩

/-- **Mapping-space identification for `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` (HTT Remark 2.3.1.4 & Fact 2.3.1.2)**:
the spaces functor class assigned to `nonDiscreteCorrespondence` has a representative `F` whose
values match the Hom functor `Hom_{Δ[1]}(-, -)`: `F(i, j)` is weakly contractible whenever `i ≤ j`
and empty when `(i, j) = (1, 0)`. -/
example :
    ∃ F : (SSet.uliftFunctor.{1, 0}).obj ((Δ[1] : SSet.{0}).op ⊗ Δ[1]) ⟶ spaces.{0},
      correspondenceToSpacesFunctor (Δ[1] : SSet.{0}) Δ[1]
          (Quotient.mk (SimplicialCorrespondence.setoid _ _) nonDiscreteCorrespondence) =
        Quotient.mk (spacesFunctorSetoid _ _) F ∧
      (∀ i j : Fin 2, i ≤ j →
        IsWeaklyContractible
          (spaces.vertexEquiv
            (F.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (vtx i), vtx j)))).obj) ∧
      IsEmpty
        ((spaces.vertexEquiv
          (F.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (vtx 1), vtx 0)))).obj _⦋0⦌) := by
  obtain ⟨F, hF, hmap⟩ :=
    correspondenceToSpacesFunctor_exists_mappingSpace_weakEquiv nonDiscreteCorrespondence
  refine ⟨F, hF, ?_, ?_⟩
  · intro i j hij
    obtain ⟨w, hw⟩ := hmap (vtx i) (vtx j)
    let P := coherentRealizationProductComparison (Δ[1] : SSet.{0}) Δ[1]
    have hP_ge := isGeometricEquivalence_coherentRealizationProductComparison (Δ[1] : SSet.{0}) Δ[1]
    have hsrc_v : ((nonDiscreteCorrespondence.sourceIdentification ≫
        pullback.fst nonDiscreteCorrespondence.projection
          (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) (vtx i)) =
        (vtx i, vtx 0) := by
      change ((prodFiberIso 0).hom ≫ pullback.fst _ _).app (op ⦋0⦌) (vtx i) = (vtx i, vtx 0)
      rw [prodFiberIso, pullback.lift_fst]
      rfl
    have htgt_v : ((nonDiscreteCorrespondence.targetIdentification ≫
        pullback.fst nonDiscreteCorrespondence.projection
          (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) (vtx j)) =
        (vtx j, vtx 1) := by
      change ((prodFiberIso 1).hom ≫ pullback.fst _ _).app (op ⦋0⦌) (vtx j) = (vtx j, vtx 1)
      rw [prodFiberIso, pullback.lift_fst]
      rfl
    let x : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) :=
      coherentRealizationObjectsIso.inv.app ((Δ[1] : SSet.{0}) ⊗ Δ[1])
        ((nonDiscreteCorrespondence.sourceIdentification ≫
          pullback.fst nonDiscreteCorrespondence.projection
            (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) (vtx i))
    let y : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) :=
      coherentRealizationObjectsIso.inv.app ((Δ[1] : SSet.{0}) ⊗ Δ[1])
        ((nonDiscreteCorrespondence.targetIdentification ≫
          pullback.fst nonDiscreteCorrespondence.projection
            (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) (vtx j))
    have hP_w : simplicialGeometricWeakEquivalences (P.map x y) :=
      ((JoyalBergner.bergnerWeakEquivalences_iff P).2 hP_ge).1 x y
    have hinv_nat : ∀ {A B : SSet.{0}} (f : A ⟶ B) (a : A _⦋0⦌),
        (coherentRealization.map f).obj (coherentRealizationObjectsIso.inv.app A a) =
          coherentRealizationObjectsIso.inv.app B (f.app (op ⦋0⦌) a) := fun f a ↦
      (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv.naturality f) a).symm
    have hP1 (z : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1])) :
        (P.obj z).1 = (coherentRealization.map (fst (Δ[1] : SSet.{0}) Δ[1])).obj z :=
      congrArg (fun F : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ _ ↦ F.obj z)
        (coherentRealizationProductComparison_π₁ (Δ[1] : SSet.{0}) Δ[1])
    have hP2 (z : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1])) :
        (P.obj z).2 = (coherentRealization.map (snd (Δ[1] : SSet.{0}) Δ[1])).obj z :=
      congrArg (fun F : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ _ ↦ F.obj z)
        (coherentRealizationProductComparison_π₂ (Δ[1] : SSet.{0}) Δ[1])
    have hPx : P.obj x =
        (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i),
          coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 0)) := by
      refine Prod.ext ?_ ?_
      · exact (hP1 x).trans ((hinv_nat (fst (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.fst hsrc_v)))
      · exact (hP2 x).trans ((hinv_nat (snd (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.snd hsrc_v)))
    have hPy : P.obj y =
        (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx j),
          coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 1)) := by
      refine Prod.ext ?_ ?_
      · exact (hP1 y).trans ((hinv_nat (fst (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.fst htgt_v)))
      · exact (hP2 y).trans ((hinv_nat (snd (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.snd htgt_v)))
    have hprod_contr : IsWeaklyContractible (P.obj x ⟶[SSet.{0}] P.obj y) := by
      rw [hPx, hPy]
      let ai : coherentRealization.obj (Δ[1] : SSet.{0}) :=
        coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx i)
      let aj : coherentRealization.obj (Δ[1] : SSet.{0}) :=
        coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx j)
      let a0 : coherentRealization.obj (Δ[1] : SSet.{0}) :=
        coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 0)
      let a1 : coherentRealization.obj (Δ[1] : SSet.{0}) :=
        coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 1)
      change IsWeaklyContractible ((ai ⟶[SSet.{0}] aj) ⊗ (a0 ⟶[SSet.{0}] a1))
      have hc1 := coherentRealization_stdSimplex1_hom_contractible hij
      have hc2 := coherentRealization_stdSimplex1_hom_contractible (by decide : (0 : Fin 2) ≤ 1)
      have htens : simplicialGeometricWeakEquivalences
          (stdSimplex.isTerminalObj₀.from _ ⊗ₘ stdSimplex.isTerminalObj₀.from _) :=
        simplicialGeometricWeakEquivalences_tensor _ _ hc1 hc2
      have : IsIso (stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{0}) ⊗ Δ[0])) :=
        isIso_of_isTerminal
          (IsTerminal.ofUniqueHom
            (fun X ↦ lift (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from X))
            (fun X g ↦ by
              apply CartesianMonoidalCategory.hom_ext
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _))
          stdSimplex.isTerminalObj₀ _
      have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ htens
        (simplicialGeometricWeakEquivalences.of_isIso
          (stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{0}) ⊗ Δ[0])))
      have hterm_eq :
          (stdSimplex.isTerminalObj₀.from (ai ⟶[SSet.{0}] aj) ⊗ₘ
            stdSimplex.isTerminalObj₀.from (a0 ⟶[SSet.{0}] a1)) ≫
          stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{0}) ⊗ Δ[0]) =
          stdSimplex.isTerminalObj₀.from ((ai ⟶[SSet.{0}] aj) ⊗ (a0 ⟶[SSet.{0}] a1)) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rwa [hterm_eq] at hcomp
    have hxy_contr : IsWeaklyContractible (x ⟶[SSet.{0}] y) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hP_w).2 hprod_contr
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw).1 hxy_contr
  · obtain ⟨w, hw⟩ := hmap (vtx 1) (vtx 0)
    let P := coherentRealizationProductComparison (Δ[1] : SSet.{0}) Δ[1]
    have hsrc_v : ((nonDiscreteCorrespondence.sourceIdentification ≫
        pullback.fst nonDiscreteCorrespondence.projection
          (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) (vtx 1)) =
        (vtx 1, vtx 0) := by
      change ((prodFiberIso 0).hom ≫ pullback.fst _ _).app (op ⦋0⦌) (vtx 1) = (vtx 1, vtx 0)
      rw [prodFiberIso, pullback.lift_fst]
      rfl
    have htgt_v : ((nonDiscreteCorrespondence.targetIdentification ≫
        pullback.fst nonDiscreteCorrespondence.projection
          (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) (vtx 0)) =
        (vtx 0, vtx 1) := by
      change ((prodFiberIso 1).hom ≫ pullback.fst _ _).app (op ⦋0⦌) (vtx 0) = (vtx 0, vtx 1)
      rw [prodFiberIso, pullback.lift_fst]
      rfl
    let x : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) :=
      coherentRealizationObjectsIso.inv.app ((Δ[1] : SSet.{0}) ⊗ Δ[1])
        ((nonDiscreteCorrespondence.sourceIdentification ≫
          pullback.fst nonDiscreteCorrespondence.projection
            (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) (vtx 1))
    let y : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) :=
      coherentRealizationObjectsIso.inv.app ((Δ[1] : SSet.{0}) ⊗ Δ[1])
        ((nonDiscreteCorrespondence.targetIdentification ≫
          pullback.fst nonDiscreteCorrespondence.projection
            (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) (vtx 0))
    have hinv_nat : ∀ {A B : SSet.{0}} (f : A ⟶ B) (a : A _⦋0⦌),
        (coherentRealization.map f).obj (coherentRealizationObjectsIso.inv.app A a) =
          coherentRealizationObjectsIso.inv.app B (f.app (op ⦋0⦌) a) := fun f a ↦
      (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv.naturality f) a).symm
    have hP1 (z : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1])) :
        (P.obj z).1 = (coherentRealization.map (fst (Δ[1] : SSet.{0}) Δ[1])).obj z :=
      congrArg (fun F : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ _ ↦ F.obj z)
        (coherentRealizationProductComparison_π₁ (Δ[1] : SSet.{0}) Δ[1])
    have hP2 (z : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1])) :
        (P.obj z).2 = (coherentRealization.map (snd (Δ[1] : SSet.{0}) Δ[1])).obj z :=
      congrArg (fun F : coherentRealization.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ _ ↦ F.obj z)
        (coherentRealizationProductComparison_π₂ (Δ[1] : SSet.{0}) Δ[1])
    have hPx : P.obj x =
        (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 1),
          coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 0)) := by
      refine Prod.ext ?_ ?_
      · exact (hP1 x).trans ((hinv_nat (fst (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.fst hsrc_v)))
      · exact (hP2 x).trans ((hinv_nat (snd (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.snd hsrc_v)))
    have hPy : P.obj y =
        (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 0),
          coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}) (vtx 1)) := by
      refine Prod.ext ?_ ?_
      · exact (hP1 y).trans ((hinv_nat (fst (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.fst htgt_v)))
      · exact (hP2 y).trans ((hinv_nat (snd (Δ[1] : SSet.{0}) Δ[1]) _).trans
          (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{0}))
            (congrArg Prod.snd htgt_v)))
    have hprod_empty : IsEmpty ((P.obj x ⟶[SSet.{0}] P.obj y) _⦋0⦌) := by
      rw [hPx, hPy]
      exact ⟨fun p ↦ coherentRealization_stdSimplex1_hom_empty.false p.1⟩
    have hxy_empty : IsEmpty ((x ⟶[SSet.{0}] y) _⦋0⦌) :=
      isEmpty_of_map_to_empty (P.map x y) hprod_empty
    exact isEmpty_of_simplicialGeometricWeakEquivalences hw hxy_empty

/-! ### Example 2: Separating two non-equivalent correspondences from `Δ[0]` to `Δ[0]` -/

private def discreteTwoToFin2 : Discrete (Fin 2) ⥤ ULift.{0, 0} (Fin 2) :=
  Discrete.functor ULift.up

private def emptyProj : nerve (Discrete (Fin 2)) ⟶ (Δ[1] : SSet.{0}) :=
  nerveMap discreteTwoToFin2 ≫ (stdSimplex.isoNerve.{0} 1).inv

private def emptyFibIso (i : Fin 2) :
    (Δ[0] : SSet.{0}) ≅ correspondenceFiber emptyProj i where
  hom := pullback.lift
    (SSet.const (ComposableArrows.mk₀ (Discrete.mk i) : (nerve (Discrete (Fin 2))) _⦋0⦌))
    (𝟙 _)
    (by
      apply (cancel_mono (stdSimplex.isoNerve.{0} 1).hom).1
      rw [Category.assoc, Category.assoc, Category.id_comp]
      have h1 : emptyProj ≫ (stdSimplex.isoNerve.{0} 1).hom = nerveMap discreteTwoToFin2 := by
        simp [emptyProj]
      rw [h1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      have hcond := congrArg
        (fun k : correspondenceFiber emptyProj i ⟶ nerve (ULift.{0, 0} (Fin 2)) ↦ k.app d z)
        (show pullback.fst emptyProj (SSet.const (vtx i)) ≫ emptyProj ≫
            (stdSimplex.isoNerve.{0} 1).hom =
          pullback.snd emptyProj (SSet.const (vtx i)) ≫ SSet.const (vtx i) ≫
            (stdSimplex.isoNerve.{0} 1).hom by
          rw [← Category.assoc, ← Category.assoc, pullback.condition])
      apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have hj := congrArg (fun c : ComposableArrows (ULift.{0, 0} (Fin 2)) d.unop.len ↦
        (c.obj j).down) hcond
      exact Discrete.ext hj.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def emptyMixedCorr : SimplicialCorrespondence (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) where
  total := nerve (Discrete (Fin 2))
  total_quasicategory := inferInstance
  projection := emptyProj
  sourceIdentification := (emptyFibIso 0).hom
  sourceEquivalence := .of_isIso _
  targetIdentification := (emptyFibIso 1).hom
  targetEquivalence := .of_isIso _

private def pointFibIso (i : Fin 2) :
    (Δ[0] : SSet.{0}) ≅ correspondenceFiber (𝟙 (Δ[1] : SSet.{0})) i where
  hom := pullback.lift (SSet.const (vtx i)) (𝟙 _) (by simp)
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.comp_id (pullback.fst _ _)]
      exact (pullback.condition (f := 𝟙 (Δ[1] : SSet.{0})) (g := SSet.const (vtx i))).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def pointMixedCorr : SimplicialCorrespondence (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) where
  total := (Δ[1] : SSet.{0})
  total_quasicategory := inferInstance
  projection := 𝟙 (Δ[1] : SSet.{0})
  sourceIdentification := (pointFibIso 0).hom
  sourceEquivalence := .of_isIso _
  targetIdentification := (pointFibIso 1).hom
  targetEquivalence := .of_isIso _

/-- The empty-mixed-hom and contractible-mixed-hom correspondences `Δ[0]` to `Δ[0]` are
not equivalent and map to distinct elements of `SpacesFunctorClass Δ[0] Δ[0]`. -/
example :
    correspondenceToSpacesFunctor (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) emptyMixedCorr) ≠
      correspondenceToSpacesFunctor (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) pointMixedCorr) := by
  intro heq
  have hcls : Quotient.mk (SimplicialCorrespondence.setoid _ _) emptyMixedCorr =
      Quotient.mk (SimplicialCorrespondence.setoid _ _) pointMixedCorr :=
    (correspondenceEquivSpacesFunctor (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})).injective heq
  have hequiv : pointMixedCorr.Equivalent emptyMixedCorr :=
    (Quotient.exact hcls).symm
  obtain ⟨e⟩ := hequiv
  let f : (Δ[1] : SSet.{0}) ⟶ nerve (Discrete (Fin 2)) := e.toFun
  have hf_proj : f ≫ emptyProj = 𝟙 (Δ[1] : SSet.{0}) := e.over_projection
  let σ : ComposableArrows (Discrete (Fin 2)) 1 :=
    f.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
  have hhom : (σ.obj 0).as = (σ.obj 1).as :=
    Discrete.eq_of_hom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have h01 : (0 : Fin 2) = 1 := by
    have hproj := congrArg (fun k : (Δ[1] : SSet.{0}) ⟶ nerve (ULift.{0, 0} (Fin 2)) ↦
      k.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))
      (show f ≫ nerveMap discreteTwoToFin2 = (stdSimplex.isoNerve.{0} 1).hom by
        have := congrArg (· ≫ (stdSimplex.isoNerve.{0} 1).hom) hf_proj
        simpa [emptyProj, Category.assoc] using this)
    have h0 := congrArg (fun c : ComposableArrows (ULift.{0, 0} (Fin 2)) 1 ↦ (c.obj 0).down) hproj
    have h1 := congrArg (fun c : ComposableArrows (ULift.{0, 0} (Fin 2)) 1 ↦ (c.obj 1).down) hproj
    have hσ0 : (σ.obj 0).as = 0 := h0
    have hσ1 : (σ.obj 1).as = 1 := h1
    rw [← hσ0, ← hσ1, hhom]
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-! ### Example 3: Marking-sensitivity regression test (distinct endpoint identifications on the same total space) -/

private def asymmetricProjFunctor : AsymmetricPoset ⥤ ULift.{0, 0} (Fin 2) where
  obj x :=
    match x with
    | .leftFalse => ⟨0⟩
    | .leftTrue => ⟨0⟩
    | .rightPt => ⟨1⟩
  map {x y} h := by
    cases x <;> cases y <;> first
      | exact homOfLE (by decide : (0 : Fin 2) ≤ 0)
      | exact homOfLE (by decide : (0 : Fin 2) ≤ 1)
      | exact homOfLE (by decide : (1 : Fin 2) ≤ 1)
      | exact False.elim (show False from leOfHom h)

private def asymmetricProj : nerve AsymmetricPoset ⟶ (Δ[1] : SSet.{0}) :=
  nerveMap asymmetricProjFunctor ≫ (stdSimplex.isoNerve.{0} 1).inv

private def leftBoolIncl : Discrete Bool ⥤ AsymmetricPoset :=
  Discrete.functor fun b ↦ if b then AsymmetricPoset.leftTrue else AsymmetricPoset.leftFalse

private def rightPtIncl : Discrete PUnit ⥤ AsymmetricPoset :=
  Discrete.functor fun _ ↦ AsymmetricPoset.rightPt

private def asymmetricSourceHom :
    nerve (Discrete Bool) ⟶ correspondenceFiber asymmetricProj 0 :=
  pullback.lift (nerveMap leftBoolIncl) (stdSimplex.isTerminalObj₀.from _) (by
    apply (cancel_mono (stdSimplex.isoNerve.{0} 1).hom).1
    rw [Category.assoc, Category.assoc]
    have h1 : asymmetricProj ≫ (stdSimplex.isoNerve.{0} 1).hom = nerveMap asymmetricProjFunctor := by
      simp [asymmetricProj]
    rw [h1]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change asymmetricProjFunctor.obj (if (σ.obj j).as then .leftTrue else .leftFalse) = ⟨0⟩
    cases (σ.obj j).as <;> rfl)

private def asymmetricSourceIso :
    nerve (Discrete Bool) ≅ correspondenceFiber asymmetricProj 0 := by
  have : IsIso asymmetricSourceHom := by
    refine (NatTrans.isIso_iff_isIso_app asymmetricSourceHom).2 fun d ↦
      (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro σ₁ σ₂ h
      have hfst : asymmetricSourceHom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0)) =
          nerveMap leftBoolIncl := pullback.lift_fst _ _ _
      have h1 := congrArg (fun z ↦ (pullback.fst asymmetricProj (SSet.const (vtx 0))).app d z) h
      have heq : (nerveMap leftBoolIncl).app d σ₁ = (nerveMap leftBoolIncl).app d σ₂ := by
        have e1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst d) σ₁
        have e2 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst d) σ₂
        exact e1.symm.trans (h1.trans e2)
      apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have hj := congrArg (fun c : ComposableArrows AsymmetricPoset d.unop.len ↦ c.obj j) heq
      change (if (σ₁.obj j).as then AsymmetricPoset.leftTrue else .leftFalse) =
        (if (σ₂.obj j).as then AsymmetricPoset.leftTrue else .leftFalse) at hj
      cases hb₁ : (σ₁.obj j).as <;> cases hb₂ : (σ₂.obj j).as <;>
        simp_all [Discrete.ext_iff]
    · intro z
      let σ : ComposableArrows AsymmetricPoset d.unop.len :=
        (pullback.fst asymmetricProj (SSet.const (vtx 0))).app d z
      have h0 : ∀ j, (asymmetricProjFunctor.obj (σ.obj j)).down = 0 := fun j ↦
        congrArg (fun k : correspondenceFiber asymmetricProj 0 ⟶ nerve (ULift.{0, 0} (Fin 2)) ↦
          ((k.app d z).obj j).down)
          (show pullback.fst asymmetricProj (SSet.const (vtx 0)) ≫
              asymmetricProj ≫ (stdSimplex.isoNerve.{0} 1).hom =
            pullback.snd asymmetricProj (SSet.const (vtx 0)) ≫ SSet.const (vtx 0) ≫
              (stdSimplex.isoNerve.{0} 1).hom by
            rw [← Category.assoc, ← Category.assoc, pullback.condition])
      let τ : ComposableArrows (Discrete Bool) d.unop.len :=
        { obj := fun j ↦ ⟨(σ.obj j).isLeftTrue⟩
          map := fun {j₁ j₂} h ↦ by
            have hle : AsymmetricPoset.le (σ.obj j₁) (σ.obj j₂) := leOfHom (σ.map h)
            have h0₂ := h0 j₂
            cases h1 : σ.obj j₁ <;> cases h2 : σ.obj j₂ <;>
              simp_all [AsymmetricPoset.le, AsymmetricPoset.isLeftTrue, asymmetricProjFunctor] <;>
              exact 𝟙 _ }
      refine ⟨τ, ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        have hfst : asymmetricSourceHom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0)) =
            nerveMap leftBoolIncl := pullback.lift_fst _ _ _
        have e1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst d) τ
        refine e1.trans (ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _))
        change (if (σ.obj j).isLeftTrue then AsymmetricPoset.leftTrue else .leftFalse) = σ.obj j
        have h0j := h0 j
        cases h : σ.obj j <;> simp_all [AsymmetricPoset.isLeftTrue, asymmetricProjFunctor]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact asIso asymmetricSourceHom

private def asymmetricTargetIso :
    nerve (Discrete PUnit) ≅ correspondenceFiber asymmetricProj 1 where
  hom := pullback.lift (nerveMap rightPtIncl) (stdSimplex.isTerminalObj₀.from _) (by
    apply (cancel_mono (stdSimplex.isoNerve.{0} 1).hom).1
    rw [Category.assoc, Category.assoc]
    have h1 : asymmetricProj ≫ (stdSimplex.isoNerve.{0} 1).hom = nerveMap asymmetricProjFunctor := by
      simp [asymmetricProj]
    rw [h1]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  inv :=
    { app := fun _ ↦ ↾fun _ ↦ { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _
        apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      let σ := (pullback.fst asymmetricProj (SSet.const (vtx 1))).app d z
      apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have h1 : (asymmetricProjFunctor.obj (σ.obj j)).down = 1 := by
        have hcond := congrArg
          (fun k : correspondenceFiber asymmetricProj 1 ⟶ nerve (ULift.{0, 0} (Fin 2)) ↦
            ((k.app d z).obj j).down)
          (show pullback.fst asymmetricProj (SSet.const (vtx 1)) ≫
            asymmetricProj ≫ (stdSimplex.isoNerve.{0} 1).hom =
            pullback.snd asymmetricProj (SSet.const (vtx 1)) ≫ SSet.const (vtx 1) ≫
            (stdSimplex.isoNerve.{0} 1).hom by
              rw [← Category.assoc, ← Category.assoc, pullback.condition])
        exact hcond
      change AsymmetricPoset.rightPt = σ.obj j
      cases h : σ.obj j <;> simp_all [asymmetricProjFunctor]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def swapBoolIso : nerve (Discrete Bool) ≅ nerve (Discrete Bool) where
  hom := nerveMap (Discrete.functor (fun b ↦ ⟨!b⟩))
  inv := nerveMap (Discrete.functor (fun b ↦ ⟨!b⟩))
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply ComposableArrows.ext (fun j ↦ Discrete.ext (Bool.not_not _))
      (fun _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply ComposableArrows.ext (fun j ↦ Discrete.ext (Bool.not_not _))
      (fun _ _ ↦ Subsingleton.elim _ _)

private def asymmetricCorrId :
    SimplicialCorrespondence (nerve (Discrete Bool)) (nerve (Discrete PUnit)) where
  total := nerve AsymmetricPoset
  total_quasicategory := inferInstance
  projection := asymmetricProj
  sourceIdentification := asymmetricSourceIso.hom
  sourceEquivalence := .of_isIso _
  targetIdentification := asymmetricTargetIso.hom
  targetEquivalence := .of_isIso _

private def asymmetricCorrSwap :
    SimplicialCorrespondence (nerve (Discrete Bool)) (nerve (Discrete PUnit)) where
  total := nerve AsymmetricPoset
  total_quasicategory := inferInstance
  projection := asymmetricProj
  sourceIdentification := swapBoolIso.hom ≫ asymmetricSourceIso.hom
  sourceEquivalence := .of_isIso _
  targetIdentification := asymmetricTargetIso.hom
  targetEquivalence := .of_isIso _

/-- **Marking-sensitivity regression test**: `asymmetricCorrId` and `asymmetricCorrSwap` have the
identical total space `nerve AsymmetricPoset`, projection `asymmetricProj`, and target
identification, differing only by swapping `Bool` in `sourceIdentification`. They are NOT
`SimplicialCorrespondence.Equivalent` and map to distinct elements of `SpacesFunctorClass`. -/
example :
    correspondenceToSpacesFunctor (nerve (Discrete Bool)) (nerve (Discrete PUnit))
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) asymmetricCorrId) ≠
      correspondenceToSpacesFunctor (nerve (Discrete Bool)) (nerve (Discrete PUnit))
        (Quotient.mk (SimplicialCorrespondence.setoid _ _) asymmetricCorrSwap) := by
  intro heq
  have hcls : Quotient.mk (SimplicialCorrespondence.setoid _ _) asymmetricCorrId =
      Quotient.mk (SimplicialCorrespondence.setoid _ _) asymmetricCorrSwap :=
    (correspondenceEquivSpacesFunctor _ _).injective heq
  obtain ⟨e⟩ := Quotient.exact hcls
  let f : nerve AsymmetricPoset ⟶ nerve AsymmetricPoset := e.toFun
  let f₀ : correspondenceFiber asymmetricProj 0 ⟶ correspondenceFiber asymmetricProj 0 :=
    SimplicialCorrespondence.fiberMap e.toFun e.over_projection 0
  have hf_proj : f ≫ nerveMap asymmetricProjFunctor = nerveMap asymmetricProjFunctor := by
    have h1 := congrArg (· ≫ (stdSimplex.isoNerve.{0} 1).hom) e.over_projection
    simpa only [asymmetricCorrId, asymmetricCorrSwap, asymmetricProj, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] using h1
  -- From `e.source_comm`, `f` must send `leftTrue` to `leftFalse`:
  let k : nerve (Discrete Bool) ⟶ nerve (Discrete Bool) :=
    (asymmetricCorrId.sourceIdentification ≫ f₀) ≫ asymmetricSourceIso.inv
  have hhom : AreHomotopic k (asymmetricCorrSwap.sourceIdentification ≫ asymmetricSourceIso.inv) :=
    AreHomotopic.comp_right asymmetricSourceIso.inv e.source_comm
  have htrue := vertex_eq_of_areHomotopic_nerve_discrete hhom (ComposableArrows.mk₀ (Discrete.mk true))
  have hrhs_eval :
      ((asymmetricCorrSwap.sourceIdentification ≫ asymmetricSourceIso.inv).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (Discrete.mk true))).obj 0 =
      Discrete.mk false := by
    have hswap : asymmetricCorrSwap.sourceIdentification ≫ asymmetricSourceIso.inv = swapBoolIso.hom := by
      change (swapBoolIso.hom ≫ asymmetricSourceIso.hom) ≫ asymmetricSourceIso.inv = swapBoolIso.hom
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hswap]
    rfl
  have hk_true : k.app (op ⦋0⦌) (ComposableArrows.mk₀ (Discrete.mk true)) =
      ComposableArrows.mk₀ (Discrete.mk false) :=
    ComposableArrows.ext (fun j ↦ by fin_cases j; exact htrue.trans hrhs_eval)
      (fun _ _ ↦ Subsingleton.elim _ _)
  have hf_true : (f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.leftTrue)).obj 0 =
      AsymmetricPoset.leftFalse := by
    have hcomp : k ≫ asymmetricSourceIso.hom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0)) =
        nerveMap leftBoolIncl ≫ f := by
      change ((asymmetricSourceIso.hom ≫ f₀) ≫ asymmetricSourceIso.inv) ≫
        asymmetricSourceIso.hom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0)) = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
      have hfst : f₀ ≫ pullback.fst asymmetricProj (SSet.const (vtx 0)) =
          pullback.fst asymmetricProj (SSet.const (vtx 0)) ≫ f :=
        SimplicialCorrespondence.fiberMap_fst e.toFun e.over_projection 0
      rw [hfst, ← Category.assoc]
      change (asymmetricSourceHom ≫ pullback.fst _ _) ≫ f = _
      rw [asymmetricSourceHom, pullback.lift_fst]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
      (ComposableArrows.mk₀ (Discrete.mk true))
    have h2 : (nerveMap leftBoolIncl).app (op ⦋0⦌) (ComposableArrows.mk₀ (Discrete.mk true)) =
        ComposableArrows.mk₀ AsymmetricPoset.leftTrue :=
      ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have h3 : (asymmetricSourceIso.hom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0))) =
        nerveMap leftBoolIncl := by
      change asymmetricSourceHom ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    have h4 : (f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.leftTrue)) =
        (nerveMap leftBoolIncl).app (op ⦋0⦌) (ComposableArrows.mk₀ (Discrete.mk false)) := by
      rw [← h2]
      have hlhs : ((nerveMap leftBoolIncl ≫ f).app (op ⦋0⦌)) (ComposableArrows.mk₀ (Discrete.mk true)) =
          f.app (op ⦋0⦌) ((nerveMap leftBoolIncl).app (op ⦋0⦌) (ComposableArrows.mk₀ (Discrete.mk true))) :=
        rfl
      rw [← hlhs, ← h1]
      have hr : ((k ≫ asymmetricSourceIso.hom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0))).app
          (op ⦋0⦌)) (ComposableArrows.mk₀ (Discrete.mk true)) =
          ((asymmetricSourceIso.hom ≫ pullback.fst asymmetricProj (SSet.const (vtx 0))).app (op ⦋0⦌))
            (k.app (op ⦋0⦌) (ComposableArrows.mk₀ (Discrete.mk true))) := rfl
      rw [hr, hk_true, h3]
    exact congrArg (fun c : ComposableArrows AsymmetricPoset 0 ↦ c.obj 0) h4
  -- Since `f` lies over `asymmetricProj`, `f` must fix `rightPt`:
  have hf_right : (f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.rightPt)).obj 0 =
      AsymmetricPoset.rightPt := by
    have h1 : (asymmetricProjFunctor.obj
        ((f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.rightPt)).obj 0)).down = 1 :=
      congrArg (fun k : nerve AsymmetricPoset ⟶ nerve (ULift.{0, 0} (Fin 2)) ↦
        ((k.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.rightPt)).obj 0).down) hf_proj
    cases hv : (f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.rightPt)).obj 0 <;>
      simp_all [asymmetricProjFunctor]
  -- Apply `f` to the mixed 1-simplex `leftTrue ⟶ rightPt`:
  let edge : ComposableArrows AsymmetricPoset 1 :=
    ComposableArrows.mk₁ (homOfLE (by trivial : AsymmetricPoset.le .leftTrue .rightPt))
  let fedge : ComposableArrows AsymmetricPoset 1 := f.app (op ⦋1⦌) edge
  have hδ1_edge : (nerve AsymmetricPoset).map (SimplexCategory.δ (1 : Fin 2)).op edge =
      ComposableArrows.mk₀ AsymmetricPoset.leftTrue :=
    ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hδ0_edge : (nerve AsymmetricPoset).map (SimplexCategory.δ (0 : Fin 2)).op edge =
      ComposableArrows.mk₀ AsymmetricPoset.rightPt :=
    ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hsrc : fedge.obj 0 = AsymmetricPoset.leftFalse := by
    have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) edge
    have h0 := congrArg (fun c : ComposableArrows AsymmetricPoset 0 ↦ c.obj 0) hnat
    have h1 : ((nerve AsymmetricPoset).map (SimplexCategory.δ (1 : Fin 2)).op ≫ f.app (op ⦋0⦌)) edge =
        f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.leftTrue) :=
      congrArg (f.app (op ⦋0⦌)) hδ1_edge
    exact h0.symm.trans ((congrArg (fun c : ComposableArrows AsymmetricPoset 0 ↦ c.obj 0) h1).trans hf_true)
  have htgt : fedge.obj 1 = AsymmetricPoset.rightPt := by
    have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) edge
    have h0 := congrArg (fun c : ComposableArrows AsymmetricPoset 0 ↦ c.obj 0) hnat
    have h1 : ((nerve AsymmetricPoset).map (SimplexCategory.δ (0 : Fin 2)).op ≫ f.app (op ⦋0⦌)) edge =
        f.app (op ⦋0⦌) (ComposableArrows.mk₀ AsymmetricPoset.rightPt) :=
      congrArg (f.app (op ⦋0⦌)) hδ0_edge
    exact h0.symm.trans ((congrArg (fun c : ComposableArrows AsymmetricPoset 0 ↦ c.obj 0) h1).trans hf_right)
  have hle : AsymmetricPoset.le (fedge.obj 0) (fedge.obj 1) :=
    leOfHom (fedge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [hsrc, htgt] at hle
  exact hle

end
end HigherToposTheory.Examples.InftyCorrespondences
