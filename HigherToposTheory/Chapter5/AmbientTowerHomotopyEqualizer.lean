module

public import HigherToposTheory.Chapter6.ToposSectionLimits
import all HigherToposTheory.Chapter6.ToposSectionLimits

/-!
# The Joyal homotopy equalizer of a tower, in every universe

`ToposSectionLimits` identifies the strict limit of a tower `Y : ℕᵒᵖ ⥤ SSet.{u + 1}` of
categorical fibrations between quasicategories with the Joyal homotopy equalizer of the identity
and the shift map on `∏ₙ Yₙ` (`exists_categoricalEquivalence_towerLimit_homotopyEqualizer`).
This is the strict model of the statement that the limit of a tower of categorical fibrations is
a homotopy limit in the Joyal model structure (HTT Theorem 4.2.4.1 and Corollary 4.2.4.8 for
`ℕᵒᵖ`).

The argument uses no smallness, so it holds for towers in `SSet.{v}` for every universe `v`.
This module restates the construction and the theorem in that generality, in the namespace
`HigherToposTheory.AmbientTower`. It is used for towers of accessible ∞-categories in
`SSet.{max (u + 1) w}` (the tower case of HTT Proposition 5.4.7.3 at an ambient universe).

## Main results

* `AmbientTower.towerHomotopyEqualizer`, `AmbientTower.towerToHomotopyEqualizer`;
* `AmbientTower.exists_categoricalEquivalence_towerLimit_homotopyEqualizer`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

namespace AmbientTower

noncomputable section

/-- The product `∏_{n : ℕ} Y_n` associated to a tower `Y : ℕᵒᵖ ⥤ SSet.{v}`. -/
abbrev towerProduct (Y : ℕᵒᵖ ⥤ SSet.{v}) : SSet.{v} :=
  ∏ᶜ (fun n : ULift.{v} ℕ ↦ Y.obj (op n.down))

/-- The shift endomorphism on `towerProduct Y` sending coordinate `n` to the
transition map `Y_{n + 1} ⟶ Y_n`. -/
def towerShift (Y : ℕᵒᵖ ⥤ SSet.{v}) : towerProduct Y ⟶ towerProduct Y :=
  Pi.lift fun n : ULift.{v} ℕ ↦
    Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n.down + 1⟩ ≫
      Y.map (homOfLE (Nat.le_succ n.down)).op

/-- The diagonal-shift map `⟨𝟙, shift⟩ : P ⟶ P ⊗ P`. -/
def towerDiagShift (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    towerProduct Y ⟶ towerProduct Y ⊗ towerProduct Y :=
  lift (𝟙 (towerProduct Y)) (towerShift Y)

/-- The endpoint evaluation map `(ev_{x₀}, ev_{x₁}) : Fun(J, P) ⟶ P ⊗ P`,
where `J = SSet.coherentIso.{v}`. -/
def towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    (ihom SSet.coherentIso.{v}).obj (towerProduct Y) ⟶
      towerProduct Y ⊗ towerProduct Y :=
  lift (evalAtVertex SSet.coherentIso.x₀ (towerProduct Y))
    (evalAtVertex SSet.coherentIso.x₁ (towerProduct Y))

/-- The Joyal homotopy equalizer of `𝟙` and `towerShift Y`. -/
abbrev towerHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{v}) : SSet.{v} :=
  pullback (towerDiagShift Y) (towerCoherentEval Y)

/-- The canonical comparison map from the strict tower limit `limit Y` into
`towerHomotopyEqualizer Y`. -/
def towerToHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    limit Y ⟶ towerHomotopyEqualizer Y :=
  pullback.lift
    (Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down))
    ((Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down)) ≫
      curry (snd SSet.coherentIso.{v} (towerProduct Y)))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_fst, lift_fst, Category.comp_id, comp_evalAtVertex,
          uncurry_natural_left, uncurry_curry, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_snd, lift_snd, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
          whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
        apply Limits.Pi.hom_ext; intro ⟨n⟩
        rw [Category.assoc, towerShift, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
        exact limit.w Y (homOfLE (Nat.le_succ n)).op)

/-- The endpoint evaluation `Fun(J, P) ⟶ P ⊗ P` of a tower of quasicategories is a categorical
fibration. -/
theorem categoricalFibrations_towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{v})
    [∀ n, (Y.obj (op n)).Quasicategory] :
    categoricalFibrations (towerCoherentEval Y) := by
  have : (towerProduct Y).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  exact categoricalFibrations_coherentEval

/-- **Joyal tower homotopy equalizer theorem.** For a tower `Y : ℕᵒᵖ ⥤ SSet.{v}`
of quasicategories whose transition maps `Y_{n + 1} ⟶ Y_n` are categorical fibrations,
the canonical map `limit Y ⟶ towerHomotopyEqualizer Y` is a categorical equivalence. -/
theorem exists_categoricalEquivalence_towerLimit_homotopyEqualizer
    (Y : ℕᵒᵖ ⥤ SSet.{v}) [∀ n, (Y.obj (op n)).Quasicategory]
    (hf : ∀ n, categoricalFibrations (Y.map (homOfLE (Nat.le_succ n)).op)) :
    categoricalEquivalences (towerToHomotopyEqualizer Y) := by
  let J := SSet.coherentIso.{v}
  let L := limit Y
  let P := towerProduct Y
  let E := towerHomotopyEqualizer Y
  let u : L ⟶ E := towerToHomotopyEqualizer Y
  let f (n : ℕ) : Y.obj (op (n + 1)) ⟶ Y.obj (op n) := Y.map (homOfLE (Nat.le_succ n)).op
  let x (n : ℕ) : E ⟶ Y.obj (op n) :=
    pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
      Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
  let e (n : ℕ) : E ⊗ J ⟶ Y.obj (op n) :=
    (β_ E J).hom ≫ uncurry (pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
      (ihom J).map (Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩))
  have hMono_u : Mono u := by
    have hfst : u ≫ pullback.fst (towerDiagShift Y) (towerCoherentEval Y) =
        Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down) := pullback.lift_fst _ _ _
    have : Mono (Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down)) := by
      constructor
      intro Z a b hab
      apply limit.hom_ext; intro ⟨n⟩
      have hπ := congrArg (· ≫ Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩) hab
      simpa only [Category.assoc, Pi.lift_comp_π] using hπ
    exact mono_of_mono_fac hfst
  have hu_x (n : ℕ) : u ≫ x n = limit.π Y (op n) := by
    simp [u, x, towerToHomotopyEqualizer]
  have he_0 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ e n = x n := by
    have h1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ (β_ E J).hom =
        lift (SSet.const SSet.coherentIso.x₀) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J]
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, h1, ← comp_evalAtVertex,
      Category.assoc, ihom_map_comp_evalAtVertex]
    calc pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            evalAtVertex SSet.coherentIso.x₀ (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
        = pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerCoherentEval Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [towerCoherentEval, lift_fst_assoc]
      _ = pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerDiagShift Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [← pullback.condition_assoc]
      _ = x n := by
            dsimp only [x]
            rw [show towerDiagShift Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
                Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ =
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ from
              (lift_fst_assoc (𝟙 (towerProduct Y)) (towerShift Y) _).trans (Category.id_comp _)]
  have he_1 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ e n = x (n + 1) ≫ f n := by
    have h1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ (β_ E J).hom =
        lift (SSet.const SSet.coherentIso.x₁) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J]
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, h1, ← comp_evalAtVertex,
      Category.assoc, ihom_map_comp_evalAtVertex]
    calc pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            evalAtVertex SSet.coherentIso.x₁ (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
        = pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerCoherentEval Y ≫ snd (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [towerCoherentEval, lift_snd_assoc]
      _ = pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerDiagShift Y ≫ snd (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [← pullback.condition_assoc]
      _ = x (n + 1) ≫ f n := by
            dsimp only [x, f]; rw [Category.assoc]; congr 1
            simp only [towerDiagShift, lift_snd_assoc, towerShift, Pi.lift_comp_π]
  have hu_e (n : ℕ) : (u ▷ J) ≫ e n = fst L J ≫ limit.π Y (op n) := by
    have hswap : (u ▷ J) ≫ (β_ E J).hom = (β_ L J).hom ≫ (J ◁ u) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, hswap, Category.assoc,
      ← uncurry_natural_left, ← Category.assoc]
    have hsnd : u ≫ pullback.snd (towerDiagShift Y) (towerCoherentEval Y) =
        (Pi.lift fun m : ULift.{v} ℕ ↦ limit.π Y (op m.down)) ≫ curry (snd J P) :=
      pullback.lift_snd _ _ _
    rw [hsnd, Category.assoc, uncurry_natural_left, uncurry_natural_right, uncurry_curry]
    dsimp only [J, P]
    rw [whiskerLeft_snd_assoc, braiding_hom_snd_assoc, Pi.lift_comp_π]
  -- Define the inductive step structure cleanly:
  let StepData (n : ℕ) :=
    { k : E ⊗ J ⟶ Y.obj (op n) //
      lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ k = x n ∧
      (u ▷ J) ≫ k = fst L J ≫ limit.π Y (op n) }
  let A : (J ⊗ J).Subcomplex :=
    Subcomplex.range (lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ⊔
    Subcomplex.range (lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ⊔
    Subcomplex.range (lift (SSet.const SSet.coherentIso.x₁) (𝟙 J))
  have hA_eq : categoricalEquivalences A.ι := categoricalEquivalences_coherentSquareCup
  have hneq : SSet.coherentIso.x₀.{v} ≠ SSet.coherentIso.x₁.{v} := by
    intro h
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)
  -- For any `StepData n`, construct `G : E ⊗ (J ⊗ J) ⟶ Y.obj (op n)` and `StepData (n + 1)`.
  have hBuild : ∀ n (d : StepData n),
      ∃ G : E ⊗ (J ⊗ J) ⟶ Y.obj (op n),
        (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ G =
          fst E J ≫ (lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ d.val) ∧
        (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ G = d.val ∧
        (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ G = e n ∧
        (u ▷ (J ⊗ J)) ≫ G = fst L (J ⊗ J) ≫ limit.π Y (op n) ∧
        ∃ d' : StepData (n + 1),
          d'.val ≫ f n = (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ G := by
    intro n ⟨kn, hkn1, hknL⟩
    let rn : E ⟶ Y.obj (op n) := lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ kn
    have hurn : u ≫ rn = limit.π Y (op n) := by
      have h1 : u ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) =
          lift (𝟙 L) (SSet.const SSet.coherentIso.x₀) ≫ (u ▷ J) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
      rw [show rn = _ from rfl, ← Category.assoc, h1, Category.assoc, hknL, lift_fst_assoc,
        Category.id_comp]
    -- Build the map `gA : E ⊗ A ⟶ Y.obj (op n)` by gluing the three faces on `A`.
    let in_s0 : J ⟶ (A : SSet.{v}) :=
      Subcomplex.lift (lift (SSet.const SSet.coherentIso.x₀) (𝟙 J))
        (le_sup_left.trans le_sup_left)
    let in_t0 : J ⟶ (A : SSet.{v}) :=
      Subcomplex.lift (lift (𝟙 J) (SSet.const SSet.coherentIso.x₀))
        (le_sup_right.trans le_sup_left)
    let in_s1 : J ⟶ (A : SSet.{v}) :=
      Subcomplex.lift (lift (SSet.const SSet.coherentIso.x₁) (𝟙 J))
        le_sup_right
    classical
    let c0 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    let c1 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    have hc0_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (c0 d₁) = c0 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (c0 d₁) =
          (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J).app d₂
            ((Δ[0] : SSet.{v}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, c0] using hnat.symm
      rw [h1]; congr 1
    have hc1_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (c1 d₁) = c1 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (c1 d₁) =
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J).app d₂
            ((Δ[0] : SSet.{v}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, c1] using hnat.symm
      rw [h1]; congr 1
    have hmemA (d : SimplexCategoryᵒᵖ) (q : (A : SSet.{v}).obj d) :
        q.val.1 = c0 d ∨ q.val.2 = c0 d ∨ q.val.1 = c1 d := by
      rcases q.property with (⟨t, ht⟩ | ⟨s, hs⟩) | ⟨t, ht⟩
      · left; exact (congrArg Prod.fst ht).symm
      · right; left; exact (congrArg Prod.snd hs).symm
      · right; right; exact (congrArg Prod.fst ht).symm
    have hdisjJ (d : SimplexCategoryᵒᵖ) : c0 d ≠ c1 d := by
      intro heq
      have h0 := congrArg (fun z ↦ J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op z) heq
      have hL : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (c0 d) = SSet.coherentIso.x₀ :=
        hc0_map _
      have hR : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (c1 d) = SSet.coherentIso.x₁ :=
        hc1_map _
      exact hneq (hL.symm.trans (h0.trans hR))
    have hkn_c0 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        kn.app d ((z, c0 d) : (E ⊗ J).obj d) = rn.app d z := by
      have := ConcreteCategory.congr_hom (congr_app (rfl : rn = _) d) z
      exact this.symm
    have hkn_c1 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        kn.app d ((z, c1 d) : (E ⊗ J).obj d) = (x n).app d z :=
      ConcreteCategory.congr_hom (congr_app hkn1 d) z
    have he_c0 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        (e n).app d ((z, c0 d) : (E ⊗ J).obj d) = (x n).app d z :=
      ConcreteCategory.congr_hom (congr_app (he_0 n) d) z
    let gA : E ⊗ (A : SSet.{v}) ⟶ Y.obj (op n) :=
      { app := fun d ↦ TypeCat.ofHom fun p ↦
          if p.2.val.1 = c0 d then rn.app d p.1
          else if p.2.val.2 = c0 d then kn.app d ((p.1, p.2.val.1) : (E ⊗ J).obj d)
          else (e n).app d ((p.1, p.2.val.2) : (E ⊗ J).obj d)
        naturality := fun d₁ d₂ φ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          obtain ⟨z, q⟩ := p
          have hval (z' : E.obj d₁) (q' : (A : SSet.{v}).obj d₁) :
              (if (A.toSSet.map φ q').val.1 = c0 d₂ then rn.app d₂ (E.map φ z')
               else if (A.toSSet.map φ q').val.2 = c0 d₂ then
                 kn.app d₂ ((E.map φ z', (A.toSSet.map φ q').val.1) : (E ⊗ J).obj d₂)
               else (e n).app d₂ ((E.map φ z', (A.toSSet.map φ q').val.2) : (E ⊗ J).obj d₂)) =
              (Y.obj (op n)).map φ
                (if q'.val.1 = c0 d₁ then rn.app d₁ z'
                 else if q'.val.2 = c0 d₁ then kn.app d₁ ((z', q'.val.1) : (E ⊗ J).obj d₁)
                 else (e n).app d₁ ((z', q'.val.2) : (E ⊗ J).obj d₁)) := by
            rcases hmemA d₁ q' with h1 | h2 | h3
            · have h1' : (A.toSSet.map φ q').val.1 = c0 d₂ := by
                change J.map φ q'.val.1 = c0 d₂; rw [h1, hc0_map]
              simp only [h1, h1', ↓reduceIte]
              simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (rn.naturality φ) z'
            · have h2' : (A.toSSet.map φ q').val.2 = c0 d₂ := by
                change J.map φ q'.val.2 = c0 d₂; rw [h2, hc0_map]
              by_cases h1 : q'.val.1 = c0 d₁
              · have h1' : (A.toSSet.map φ q').val.1 = c0 d₂ := by
                  change J.map φ q'.val.1 = c0 d₂; rw [h1, hc0_map]
                simp only [h1, h1', ↓reduceIte]
                simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (rn.naturality φ) z'
              · by_cases h1' : (A.toSSet.map φ q').val.1 = c0 d₂
                · simp only [h1, h2, h1', ↓reduceIte]
                  rw [← hkn_c0 d₂ (E.map φ z'), ← h1']
                  exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
                · simp only [h1, h2, h1', h2', ↓reduceIte]
                  exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
            · have h3' : (A.toSSet.map φ q').val.1 = c1 d₂ := by
                change J.map φ q'.val.1 = c1 d₂; rw [h3, hc1_map]
              have hn1 : q'.val.1 ≠ c0 d₁ := h3.symm ▸ (hdisjJ d₁).symm
              have hn1' : (A.toSSet.map φ q').val.1 ≠ c0 d₂ := h3'.symm ▸ (hdisjJ d₂).symm
              by_cases h2 : q'.val.2 = c0 d₁
              · have h2' : (A.toSSet.map φ q').val.2 = c0 d₂ := by
                  change J.map φ q'.val.2 = c0 d₂; rw [h2, hc0_map]
                simp only [hn1, hn1', h2, h2', ↓reduceIte]
                exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
              · by_cases h2' : (A.toSSet.map φ q').val.2 = c0 d₂
                · simp only [hn1, hn1', h2, h2', ↓reduceIte]
                  rw [h3', hkn_c1, ← he_c0, ← h2']
                  exact ConcreteCategory.congr_hom ((e n).naturality φ) ((z', q'.val.2) : (E ⊗ J).obj d₁)
                · simp only [hn1, hn1', h2, h2', ↓reduceIte]
                  exact ConcreteCategory.congr_hom ((e n).naturality φ) ((z', q'.val.2) : (E ⊗ J).obj d₁)
          exact hval z q }
    have hgA_s0 : (E ◁ in_s0) ≫ gA = fst E J ≫ rn := by
      ext d ⟨z, t⟩
      change (if c0 d = c0 d then rn.app d z else _) = rn.app d z
      simp only [↓reduceIte]
    have hgA_t0 : (E ◁ in_t0) ≫ gA = kn := by
      ext d ⟨z, s⟩
      change (if s = c0 d then rn.app d z else if c0 d = c0 d then kn.app d ((z, s) : (E ⊗ J).obj d) else _) =
        kn.app d ((z, s) : (E ⊗ J).obj d)
      by_cases hs : s = c0 d
      · simp only [hs, ↓reduceIte, hkn_c0]
      · simp only [hs, ↓reduceIte]
    have hgA_s1 : (E ◁ in_s1) ≫ gA = e n := by
      ext d ⟨z, t⟩
      change (if c1 d = c0 d then rn.app d z
        else if t = c0 d then kn.app d ((z, c1 d) : (E ⊗ J).obj d)
        else (e n).app d ((z, t) : (E ⊗ J).obj d)) = (e n).app d ((z, t) : (E ⊗ J).obj d)
      have hne : c1 d ≠ c0 d := (hdisjJ d).symm
      by_cases ht : t = c0 d
      · simp only [hne, ht, ↓reduceIte]
        rw [hkn_c1, he_c0]
      · simp only [hne, ht, ↓reduceIte]
    have hAgree1 : (L ◁ A.ι) ≫ (fst L (J ⊗ J) ≫ limit.π Y (op n)) = (u ▷ (A : SSet.{v})) ≫ gA := by
      ext d ⟨l, q⟩
      change (limit.π Y (op n)).app d l =
        if q.val.1 = c0 d then rn.app d (u.app d l)
        else if q.val.2 = c0 d then kn.app d ((u.app d l, q.val.1) : (E ⊗ J).obj d)
        else (e n).app d ((u.app d l, q.val.2) : (E ⊗ J).obj d)
      have h1 : rn.app d (u.app d l) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app hurn d) l
      have h2 (s : J.obj d) : kn.app d ((u.app d l, s) : (E ⊗ J).obj d) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app hknL d) ((l, s) : (L ⊗ J).obj d)
      have h3 (t : J.obj d) : (e n).app d ((u.app d l, t) : (E ⊗ J).obj d) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app (hu_e n) d) ((l, t) : (L ⊗ J).obj d)
      split_ifs
      · exact h1.symm
      · exact (h2 _).symm
      · exact (h3 _).symm
    have hTermFib : categoricalFibrations (terminal.from (Y.obj (op n))) := by
      let := joyalModelCategory.{v}
      rw [← joyalModelCategory_classes.{v}.2.2]
      exact (joyalModelCategory_isFibrant_iff (Y.obj (op n))).2 inferInstance |>.mem
    obtain ⟨Gn, _, hGnL, hGnA⟩ := exists_relative_lift_of_trivialCofibration (u := u) (j := A.ι) hA_eq
      hTermFib (fst L (J ⊗ J) ≫ limit.π Y (op n)) gA hAgree1 (terminal.from (E ⊗ (J ⊗ J)))
      (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have hGn_s0 : (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ Gn = fst E J ≫ rn := by
      have hfac : lift (SSet.const SSet.coherentIso.x₀) (𝟙 J) = in_s0 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_s0]
    have hGn_t0 : (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ Gn = kn := by
      have hfac : lift (𝟙 J) (SSet.const SSet.coherentIso.x₀) = in_t0 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_t0]
    have hGn_s1 : (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ Gn = e n := by
      have hfac : lift (SSet.const SSet.coherentIso.x₁) (𝟙 J) = in_s1 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_s1]
    -- Step 2: Lift `Gn|_{t = x₁}` along `f n : Y_{n + 1} ⟶ Y_n` relative to `u □ ({x₁} ↪ J)`.
    let j1 : (Δ[0] : SSet.{v}) ⟶ J := SSet.const SSet.coherentIso.x₁
    have hj1_mono : Mono j1 :=
      mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext _ _ : _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _)
    have hj1_eq : categoricalEquivalences j1 := by
      apply categoricalEquivalences.of_postcomp _ (terminal.from J)
        (categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      have : IsIso (j1 ≫ terminal.from J) :=
        isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
      exact categoricalEquivalences.of_isIso _
    let base2 : E ⊗ J ⟶ Y.obj (op n) := (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ Gn
    have hAgree2 : (L ◁ j1) ≫ (fst L J ≫ limit.π Y (op (n + 1))) =
        (u ▷ (Δ[0] : SSet.{v})) ≫ (fst E (Δ[0] : SSet.{v}) ≫ x (n + 1)) := by
      rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hu_x (n + 1)]
    have hBaseL2 : (u ▷ J) ≫ base2 = (fst L J ≫ limit.π Y (op (n + 1))) ≫ f n := by
      dsimp only [base2]
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, hGnL, whiskerLeft_fst_assoc,
        Category.assoc]
      exact congrArg (fst L J ≫ ·) (limit.w Y (homOfLE (Nat.le_succ n)).op).symm
    have hBaseA2 : (E ◁ j1) ≫ base2 = (fst E (Δ[0] : SSet.{v}) ≫ x (n + 1)) ≫ f n := by
      dsimp only [base2]
      have hcomm : j1 ≫ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁) =
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J) ≫
            lift (SSet.const SSet.coherentIso.x₁) (𝟙 J) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [j1, J, SSet.comp_const]
      rw [← Category.assoc, ← whiskerLeft_comp, hcomm, whiskerLeft_comp, Category.assoc, hGn_s1]
      have hpt : (E ◁ (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J)) =
          fst E (Δ[0] : SSet.{v}) ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
      rw [hpt, Category.assoc, he_1 n]
      simp only [x, Category.assoc]
    obtain ⟨kn1, hkn1_f, hkn1_L, hkn1_A⟩ := exists_relative_lift_of_trivialCofibration (u := u)
      (j := j1) hj1_eq (hf n) (fst L J ≫ limit.π Y (op (n + 1)))
      (fst E (Δ[0] : SSet.{v}) ≫ x (n + 1)) hAgree2 base2 hBaseL2 hBaseA2
    have hkn1_1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ kn1 = x (n + 1) := by
      have hfac : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) =
          lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E) ≫ (E ◁ j1) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [j1, J, SSet.comp_const]
      rw [hfac, Category.assoc, hkn1_A, lift_fst_assoc, Category.id_comp]
    exact ⟨Gn, hGn_s0, hGn_t0, hGn_s1, hGnL, ⟨⟨kn1, hkn1_1, hkn1_L⟩, hkn1_f⟩⟩
  -- Run the recursion over `n : ℕ`.
  let base0 : StepData 0 :=
    ⟨fst E J ≫ x 0, by rw [lift_fst_assoc, Category.id_comp],
      by rw [whiskerRight_fst_assoc, hu_x 0]⟩
  let recStep (n : ℕ) (d : StepData n) : StepData (n + 1) :=
    (Classical.choose_spec (hBuild n d)).2.2.2.2.choose
  let kData : ∀ n, StepData n := fun n ↦ Nat.rec base0 recStep n
  let k (n : ℕ) : E ⊗ J ⟶ Y.obj (op n) := (kData n).val
  let G (n : ℕ) : E ⊗ (J ⊗ J) ⟶ Y.obj (op n) := Classical.choose (hBuild n (kData n))
  have hG_s0 (n : ℕ) : (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ G n =
      fst E J ≫ (lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ k n) :=
    (Classical.choose_spec (hBuild n (kData n))).1
  have hG_t0 (n : ℕ) : (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ G n = k n :=
    (Classical.choose_spec (hBuild n (kData n))).2.1
  have hG_s1 (n : ℕ) : (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ G n = e n :=
    (Classical.choose_spec (hBuild n (kData n))).2.2.1
  have hk_1 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ k n = x n :=
    (kData n).property.1
  have hk_L (n : ℕ) : (u ▷ J) ≫ k n = fst L J ≫ limit.π Y (op n) :=
    (kData n).property.2
  have hk_succ (n : ℕ) : k (n + 1) ≫ f n =
      (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ G n :=
    (Classical.choose_spec (hBuild n (kData n))).2.2.2.2.choose_spec
  -- Retraction `r : E ⟶ L` with `u ≫ r = 𝟙 L`.
  let rCoord (n : ℕ) : E ⟶ Y.obj (op n) := lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ k n
  have hr_step (n : ℕ) : rCoord (n + 1) ≫ f n = rCoord n := by
    dsimp only [rCoord]
    rw [Category.assoc, hk_succ n]
    have hcomm : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫
        (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) =
        lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫
          (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [J]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
    rw [← Category.assoc, hcomm, Category.assoc, hG_s0 n, lift_fst_assoc, Category.id_comp]
  have hr_nat : ∀ {m n : ℕ} (h : m ≤ n), rCoord n ≫ Y.map (homOfLE h).op = rCoord m := by
    intro m n h
    induction h with
    | refl => rw [show (homOfLE (le_refl m)).op = 𝟙 (op m) from rfl, Y.map_id, Category.comp_id]
    | @step k hmk ih =>
      have hfac : homOfLE (Nat.le_succ_of_le hmk) = homOfLE hmk ≫ homOfLE (Nat.le_succ k) := rfl
      rw [hfac, op_comp, Y.map_comp, ← Category.assoc, hr_step k, ih]
  let r : E ⟶ L := limit.lift Y
    { pt := E
      π :=
        { app := fun ⟨n⟩ ↦ rCoord n
          naturality := fun ⟨n⟩ ⟨m⟩ φ ↦ by
            simp only [Functor.const_obj_map]
            exact (Category.id_comp (rCoord m)).trans (hr_nat (leOfHom φ.unop)).symm } }
  have hr_π (n : ℕ) : r ≫ limit.π Y (op n) = rCoord n := limit.lift_π _ (op n)
  have hur : u ≫ r = 𝟙 L := by
    apply limit.hom_ext; intro ⟨n⟩
    rw [Category.assoc, hr_π n, Category.id_comp]
    have h1 : u ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) =
        lift (𝟙 L) (SSet.const SSet.coherentIso.x₀) ≫ (u ▷ J) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
    rw [show rCoord n = _ from rfl, ← Category.assoc, h1, Category.assoc, hk_L n,
      lift_fst_assoc, Category.id_comp]
  -- Coherent homotopy `H : E ⊗ J ⟶ E` from `r ≫ u` to `𝟙 E`.
  let H1 : E ⊗ J ⟶ P := Pi.lift fun n : ULift.{v} ℕ ↦ k n.down
  let twist : J ⊗ (E ⊗ J) ⟶ E ⊗ (J ⊗ J) :=
    lift (snd J (E ⊗ J) ≫ fst E J) (lift (snd J (E ⊗ J) ≫ snd E J) (fst J (E ⊗ J)))
  let H2 : E ⊗ J ⟶ (ihom J).obj P :=
    curry (Pi.lift fun n : ULift.{v} ℕ ↦ twist ≫ G n.down)
  let H : E ⊗ J ⟶ E := pullback.lift H1 H2 (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
        lift_fst, lift_fst, Category.comp_id, comp_evalAtVertex, uncurry_curry]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc]
      have htw : lift (SSet.const SSet.coherentIso.x₀) (𝟙 (E ⊗ J)) ≫ twist =
          E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, hG_t0 n]
    · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
        lift_snd, lift_snd, comp_evalAtVertex, uncurry_curry]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, towerShift, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
        Category.assoc, Pi.lift_comp_π, ← Category.assoc]
      have htw : lift (SSet.const SSet.coherentIso.x₁) (𝟙 (E ⊗ J)) ≫ twist =
          E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, hk_succ n])
  have hH_0 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ H = r ≫ u := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π]
      change rCoord n = r ≫ (u ≫ x n)
      rw [hu_x n, hr_π n]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      apply uncurry_injective
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [uncurry_natural_left, uncurry_curry, Category.assoc, Pi.lift_comp_π,
        uncurry_natural_left,
        show u ≫ pullback.snd (towerDiagShift Y) (towerCoherentEval Y) =
          (Pi.lift fun m : ULift.{v} ℕ ↦ limit.π Y (op m.down)) ≫
            curry (snd J P) from pullback.lift_snd _ _ _,
        uncurry_natural_left, uncurry_curry, Category.assoc, Category.assoc,
        whiskerLeft_snd_assoc, Pi.lift_comp_π, ← Category.assoc, ← Category.assoc]
      have htw : (J ◁ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀)) ≫ twist =
          (β_ J E).hom ≫ (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, Category.assoc, hG_s0 n, braiding_hom_fst_assoc, ← Category.assoc]
      simp only [Category.assoc, hr_π n, whiskerLeft_snd_assoc]
      rfl
  have hH_1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 E := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π, hk_1 n]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply uncurry_injective
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [uncurry_natural_left, uncurry_curry, Category.assoc, Pi.lift_comp_π, ← Category.assoc]
      have htw : (J ◁ lift (𝟙 E) (SSet.const SSet.coherentIso.x₁)) ≫ twist =
          (β_ J E).hom ≫ (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, Category.assoc, hG_s1 n]
      dsimp only [e]
      rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, uncurry_natural_right]
  -- Conclude `categoricalEquivalences u` from `u ≫ r = 𝟙 L` and the coherent homotopy `H`.
  have hP_Q : P.Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  have hJP_Q : ((ihom J).obj P).Quasicategory := functorSimplicialSet_quasicategory J P
  have hPP_Q : (P ⊗ P).Quasicategory := SSet.quasicategory_of_innerFibration (snd P P)
  have hE_Q : E.Quasicategory := by
    have hpb_fib : categoricalFibrations (pullback.fst (towerDiagShift Y) (towerCoherentEval Y)) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
        (categoricalFibrations_towerCoherentEval Y)
    have : InnerFibration (pullback.fst (towerDiagShift Y) (towerCoherentEval Y)) :=
      ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hpb_fib).1
    exact SSet.quasicategory_of_innerFibration (pullback.fst (towerDiagShift Y) (towerCoherentEval Y))
  have hL_Q : L.Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hE_Q.hornFilling hi0 hin (σ ≫ u)
    exact ⟨τ ≫ r, by rw [← Category.assoc, ← hτ, Category.assoc, hur, Category.comp_id]⟩
  have : (SSet.coherentIso.{v}).KanComplex := coherentIso_kanComplex
  have hru_hom : AreHomotopic (r ≫ u) (𝟙 E) :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ (r ≫ u) (𝟙 E)).2 ⟨H, hH_0, hH_1⟩
  exact (categoricalEquivalences_iff_exists_inverse u).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hur.symm ▸ AreHomotopic.refl _),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hru_hom⟩

end

end AmbientTower

end HigherToposTheory
