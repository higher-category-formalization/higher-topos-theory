module

import HigherToposTheory.Chapter7.AcyclicFiberHomology
import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Concrete witnesses for acyclic-fiber homology and skeletal pullback gluing

1. For `B = ∂Δ[2]` and `p = fst B Δ[1] : B ⊗ Δ[1] ⟶ B`, we prove that `p` is not a right fibration
   (by exhibiting an unfillable `Λ[2, 2]`-horn) and exercise the one-step skeletal gluing theorem
   `quasiIso_chainComplexMap_pullback_skeletonOfMono_succ` at `d = 1` with `ℤ`-coefficients.
2. For `B = ∂Δ[2]` and `p = fst B coherentIso : B ⊗ coherentIso ⟶ B`, we prove that `p` is a Kan
   fibration, identify its strict vertex fibers with `coherentIso` (which has distinct vertices
   `x₀ ≠ x₁`), verify integral acyclicity of every vertex fiber, and conclude
   `QuasiIso (SSet.chainComplexMap p (ModuleCat.of ℤ ℤ))` via
   `quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.AcyclicFiberHomology

private lemma quasiIso_chainComplexMap_of_isIso_int {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    QuasiIso (SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)) := by
  have : IsIso (SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (ModuleCat.of ℤ ℤ)).map f))
  infer_instance

/-- The interval projection `fst (∂Δ[2]) Δ[1] : ∂Δ[2] ⊗ Δ[1] ⟶ ∂Δ[2]` is not a right fibration:
the right horn `Λ[2, 2] ⟶ Δ[1]` sending `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 1` has no filler in `Δ[1]`. -/
theorem not_rightFibrations_fst_circle_interval :
    ¬ rightFibrations (fst (∂Δ[2] : SSet.{0}) (Δ[1] : SSet.{0})) := by
  intro hp
  let B : SSet.{0} := (∂Δ[2] : SSet.{0})
  let p : B ⊗ (Δ[1] : SSet.{0}) ⟶ B := fst B Δ[1]
  have hv₀ : stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3) ∈ (boundary.{0} 2).obj (op ⦋0⦌) := by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨(1 : Fin 3), ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    exact (by decide : (0 : Fin 3) ≠ 1) hk
  let b₀ : B _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3), hv₀⟩
  let g : (Δ[2] : SSet.{0}) ⟶ B := SSet.const b₀
  let hornMap : (Λ[2, (2 : Fin 3)] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
    { app := fun ⟨m⟩ ↦ ↾fun ⟨x, hx⟩ ↦
        stdSimplex.objMk
          { toFun := fun k ↦ if stdSimplex.asOrderHom x k = 1 then 0 else 1
            monotone' := by
              intro a b hab
              have hnot01 : ¬ ((0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x) ∧
                  (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x)) := by
                rintro ⟨h0, h1⟩
                rw [mem_horn_iff] at hx
                apply hx
                rw [Set.eq_univ_iff_forall]
                intro j
                fin_cases j
                · exact Or.inl h0
                · exact Or.inl h1
                · exact Or.inr rfl
              have hle := (stdSimplex.asOrderHom x).monotone hab
              by_cases ha : stdSimplex.asOrderHom x a = 1
              · simp [ha]
              · by_cases hb : stdSimplex.asOrderHom x b = 1
                · have h0 : stdSimplex.asOrderHom x a = 0 := by
                    have hle' : stdSimplex.asOrderHom x a ≤ 1 := hb ▸ hle
                    have hlt : (stdSimplex.asOrderHom x a).val < 1 :=
                      lt_of_le_of_ne (Fin.le_iff_val_le_val.1 hle') (Fin.val_ne_of_ne ha)
                    exact Fin.ext (Nat.lt_one_iff.1 hlt)
                  exact (hnot01 ⟨⟨a, h0⟩, ⟨b, hb⟩⟩).elim
                · simp [ha, hb] }
      naturality := fun _ _ _ ↦ by
        ext ⟨x, _⟩
        apply stdSimplex.ext
        intro k
        rfl }
  let f : (Λ[2, (2 : Fin 3)] : SSet.{0}) ⟶ B ⊗ (Δ[1] : SSet.{0}) :=
    lift (Λ[2, (2 : Fin 3)].ι ≫ g) hornMap
  have sq : CommSq f Λ[2, (2 : Fin 3)].ι p g := ⟨by simp [f, p]⟩
  have hlift : HasLiftingProperty Λ[2, (2 : Fin 3)].ι p :=
    hp Λ[2, (2 : Fin 3)].ι (rightHornInclusions.intro 2 (by decide))
  obtain ⟨fill⟩ := (hlift.sq_hasLift sq).exists_lift
  let σ : (Δ[2] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := fill.l ≫ snd B Δ[1]
  have hfac : Λ[2, (2 : Fin 3)].ι ≫ σ = hornMap := by
    dsimp only [σ]
    rw [← Category.assoc, fill.fac_left]
    simp [f]
  have hmem0 : stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3) ∈
      (horn.{0} 2 (2 : Fin 3)).obj (op ⦋0⦌) := by
    rw [mem_horn_iff]
    intro huniv
    rcases (Set.eq_univ_iff_forall.1 huniv) (1 : Fin 3) with ⟨k, hk⟩ | hne
    · fin_cases k
      exact (by decide : (0 : Fin 3) ≠ 1) hk
    · exact (by decide : (1 : Fin 3) ≠ 2) hne
  have hmem1 : stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 3) ∈
      (horn.{0} 2 (2 : Fin 3)).obj (op ⦋0⦌) := by
    rw [mem_horn_iff]
    intro huniv
    rcases (Set.eq_univ_iff_forall.1 huniv) (0 : Fin 3) with ⟨k, hk⟩ | hne
    · fin_cases k
      exact (by decide : (1 : Fin 3) ≠ 0) hk
    · exact (by decide : (0 : Fin 3) ≠ 2) hne
  let s2 : (Δ[1] : SSet.{0}) _⦋2⦌ := σ.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hnat (v : Fin 3)
      (hv : stdSimplex.obj₀Equiv.{0}.symm v ∈ (horn.{0} 2 (2 : Fin 3)).obj (op ⦋0⦌)) :
      stdSimplex.asOrderHom s2 v = (if v = 1 then 0 else 1) := by
    let θ : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ v
    have hθ : (Δ[2] : SSet.{0}).map θ.op (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) =
        stdSimplex.obj₀Equiv.{0}.symm v := by
      apply stdSimplex.ext
      intro k
      fin_cases k
      rfl
    have h1 : (Δ[1] : SSet.{0}).map θ.op s2 = σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{0}.symm v) := by
      rw [← hθ]
      exact (congrFun (congrArg (fun φ : (Δ[2] : SSet.{0}) _⦋2⦌ ⟶ (Δ[1] : SSet.{0}) _⦋0⦌ ↦
        (φ : _ → _)) (σ.naturality θ.op)) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
    have h2 : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{0}.symm v) =
        hornMap.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.{0}.symm v, hv⟩ :=
      congrFun (congrArg (fun φ : (Λ[2, (2 : Fin 3)] : SSet.{0}) _⦋0⦌ ⟶ (Δ[1] : SSet.{0}) _⦋0⦌ ↦
        (φ : _ → _)) (congrArg (fun m ↦ m.app (op ⦋0⦌)) hfac)) ⟨stdSimplex.obj₀Equiv.{0}.symm v, hv⟩
    exact congrArg (fun y ↦ stdSimplex.asOrderHom y 0) (h1.trans h2)
  have h0 : stdSimplex.asOrderHom s2 0 = 1 := by simpa using hnat 0 hmem0
  have h1 : stdSimplex.asOrderHom s2 1 = 0 := by simpa using hnat 1 hmem1
  have hle : stdSimplex.asOrderHom s2 0 ≤ stdSimplex.asOrderHom s2 1 :=
    (stdSimplex.asOrderHom s2).monotone (by decide : (0 : Fin 3) ≤ 1)
  rw [h0, h1] at hle
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle

/-- Skeletal successor gluing on the simplicial circle `B = ∂Δ[2]` at `d = 1` for the interval
projection `p = fst B Δ[1] : B ⊗ Δ[1] ⟶ B` with `ℤ`-coefficients. -/
theorem example_skeletal_step_circle_cylinder :
    let B : SSet.{0} := (∂Δ[2] : SSet.{0})
    let p : B ⊗ (Δ[1] : SSet.{0}) ⟶ B := fst B Δ[1]
    let i : ((⊥ : B.Subcomplex) : SSet.{0}) ⟶ B := (⊥ : B.Subcomplex).ι
    QuasiIso (SSet.chainComplexMap (pullback.fst (SSet.skeletonOfMono i 2).ι p)
      (ModuleCat.of ℤ ℤ)) := by
  intro B p i
  have hProj (X : SSet.{0}) (g : X ⟶ B) :
      QuasiIso (SSet.chainComplexMap (pullback.fst g p) (ModuleCat.of ℤ ℤ)) := by
    let e : X ⊗ (Δ[1] : SSet.{0}) ≅ pullback g p :=
      { hom := pullback.lift (fst X Δ[1]) (g ▷ Δ[1]) (by simp [p])
        inv := lift (pullback.fst g p) (pullback.snd g p ≫ snd B Δ[1])
        hom_inv_id := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        inv_hom_id := by
          apply pullback.hom_ext
          · simp
          · apply CartesianMonoidalCategory.hom_ext
            · simp [← pullback.condition, p]
            · simp }
    have hfst : e.hom ≫ pullback.fst g p = fst X Δ[1] := pullback.lift_fst _ _ _
    have hFstQI : QuasiIso (SSet.chainComplexMap (fst X (Δ[1] : SSet.{0})) (ModuleCat.of ℤ ℤ)) := by
      refine quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (ModuleCat.of ℤ ℤ) ?_
      refine ⟨SSet.ι₀, ?_, ?_⟩
      · let H : (X ⊗ (Δ[1] : SSet.{0})) ⊗ (Δ[1] : SSet.{0}) ⟶ X ⊗ (Δ[1] : SSet.{0}) :=
          lift (fst (X ⊗ Δ[1]) Δ[1] ≫ fst X Δ[1])
            (lift (fst (X ⊗ Δ[1]) Δ[1] ≫ snd X Δ[1]) (snd (X ⊗ Δ[1]) Δ[1]) ≫
              standardSimplexCylinderCollapse 1)
        refine ⟨⟨H, ?_, ?_, ?_⟩⟩
        · apply CartesianMonoidalCategory.hom_ext
          · simp [H, SSet.ι₀]
          · have hl : SSet.ι₀ ≫ lift (fst (X ⊗ Δ[1]) Δ[1] ≫ snd X Δ[1]) (snd (X ⊗ Δ[1]) Δ[1]) =
                snd X Δ[1] ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₀]
              · simp [SSet.ι₀, SSet.comp_const]
            simp only [H, CartesianMonoidalCategory.comp_lift,
              CartesianMonoidalCategory.lift_snd, ← Category.assoc, hl]
            rw [Category.assoc, (standardSimplexCylinderCollapse_endpoints 1).1,
              SSet.comp_const]
            simp [SSet.ι₀, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext
          · simp [H, SSet.ι₁]
          · have hl : SSet.ι₁ ≫ lift (fst (X ⊗ Δ[1]) Δ[1] ≫ snd X Δ[1]) (snd (X ⊗ Δ[1]) Δ[1]) =
                snd X Δ[1] ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₁]
              · simp [SSet.ι₁, SSet.comp_const]
            simp only [H, CartesianMonoidalCategory.comp_lift,
              CartesianMonoidalCategory.lift_snd, ← Category.assoc, hl]
            rw [Category.assoc, (standardSimplexCylinderCollapse_endpoints 1).2]
            simp
        · apply NatTrans.ext
          funext m
          apply ConcreteCategory.hom_ext
          rintro ⟨x, _⟩
          exact x.property.elim
      · rw [show SSet.ι₀ ≫ fst X (Δ[1] : SSet.{0}) = 𝟙 X from SSet.ι₀_fst X]
        exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
    have : IsIso e.hom := Iso.isIso_hom e
    have : QuasiIso (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ)) :=
      quasiIso_chainComplexMap_of_isIso_int e.hom
    have : QuasiIso (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ) ≫
        SSet.chainComplexMap (pullback.fst g p) (ModuleCat.of ℤ ℤ)) := by
      change QuasiIso ((((SSet.chainComplexFunctor _).obj _).map e.hom) ≫
        (((SSet.chainComplexFunctor _).obj _).map (pullback.fst g p)))
      rw [← Functor.map_comp, hfst]
      exact hFstQI
    exact quasiIso_of_comp_left
      (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ))
      (SSet.chainComplexMap (pullback.fst g p) (ModuleCat.of ℤ ℤ))
  have := hProj _ (SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.skeletonOfMono i 1).ι)
  have := hProj _ (SSet.relativeCellComplexOfMono.b i 1 ≫ (SSet.skeletonOfMono i 2).ι)
  have := hProj _ (SSet.skeletonOfMono i 1).ι
  exact quasiIso_chainComplexMap_pullback_skeletonOfMono_succ (ModuleCat.of ℤ ℤ) p i 1

/-- The coherent interval has two distinct vertices `x₀ ≠ x₁`. -/
theorem coherentIso_x₀_ne_x₁ : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} := by
  intro h
  have h0 := congrArg (fun c ↦ c.obj 0) h
  exact (by decide : WalkingIso.zero ≠ WalkingIso.one) h0

/-- The coherent-interval projection `fst (∂Δ[2]) coherentIso : ∂Δ[2] ⊗ coherentIso ⟶ ∂Δ[2]` is
a Kan fibration whose strict vertex fibers are isomorphic to `coherentIso` and `ℤ`-acyclic, so
`quasiIso_chainComplexMap_of_kanFibration_acyclicFibers` yields an integral quasi-isomorphism. -/
theorem example_coherentIso_projection_over_circle :
    QuasiIso (SSet.chainComplexMap
      (fst (∂Δ[2] : SSet.{0}) coherentIso.{0}) (ModuleCat.of ℤ ℤ)) := by
  let B : SSet.{0} := (∂Δ[2] : SSet.{0})
  let p : B ⊗ coherentIso.{0} ⟶ B := fst B coherentIso.{0}
  have : HomotopicalAlgebra.Fibration p := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro X Y j hj
    have hMono : Mono j := by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff,
        MorphismProperty.ofHoms_iff] at hj
      obtain ⟨n, k, hEq⟩ := hj
      exact (MorphismProperty.monomorphisms SSet.{0}).arrow_mk_iso_iff (eqToIso hEq) |>.2
        inferInstance
    exact coherentIso.rlp_cylinder_fst B j hMono
  have hCoherentQI :
      QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from coherentIso.{0})
        (ModuleCat.of ℤ ℤ)) := by
    refine quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (ModuleCat.of ℤ ℤ) ?_
    let s : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0} := SSet.const coherentIso.x₀
    refine ⟨s, ?_, ?_⟩
    · refine ⟨homotopyOfCoherentCylinder coherentIso.sourceContraction ?_ ?_⟩
      · rw [coherentIso.sourceContraction_equations.1]
        exact (SSet.comp_const _ _).symm
      · exact coherentIso.sourceContraction_equations.2.1
    · rw [show s ≫ stdSimplex.isTerminalObj₀.from coherentIso.{0} = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  refine quasiIso_chainComplexMap_of_kanFibration_acyclicFibers (ModuleCat.of ℤ ℤ) p fun b ↦ ?_
  let e : coherentIso.{0} ≅ pullback p b :=
    { hom := pullback.lift (lift (stdSimplex.isTerminalObj₀.from _ ≫ b) (𝟙 _))
        (stdSimplex.isTerminalObj₀.from _) (by simp [p])
      inv := pullback.fst p b ≫ snd B coherentIso.{0}
      hom_inv_id := by simp
      inv_hom_id := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, pullback.lift_fst_assoc,
              CartesianMonoidalCategory.lift_fst, Category.id_comp]
            rw [← Category.assoc, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext
                ((pullback.fst p b ≫ snd B coherentIso.{0}) ≫ stdSimplex.isTerminalObj₀.from _)
                (pullback.snd p b),
              ← pullback.condition]
          · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hsnd : e.hom ≫ pullback.snd p b = stdSimplex.isTerminalObj₀.from coherentIso.{0} :=
    pullback.lift_snd _ _ _
  have : IsIso e.hom := Iso.isIso_hom e
  have : QuasiIso (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ)) :=
    quasiIso_chainComplexMap_of_isIso_int e.hom
  have : QuasiIso (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ) ≫
      SSet.chainComplexMap (pullback.snd p b) (ModuleCat.of ℤ ℤ)) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj _).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj _).map (pullback.snd p b)))
    rw [← Functor.map_comp, hsnd]
    exact hCoherentQI
  exact quasiIso_of_comp_left
    (SSet.chainComplexMap e.hom (ModuleCat.of ℤ ℤ))
    (SSet.chainComplexMap (pullback.snd p b) (ModuleCat.of ℤ ℤ))

end HigherToposTheory.Examples.AcyclicFiberHomology
