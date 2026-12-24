module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTargetTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter4.PointedMappingFibration

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌)

private abbrev V := (Δ[0] : SSet.{u + 1})

private def identityCommaPoint : V ⟶ originalComma f (imageVertex f x) :=
  pullback.lift (SSet.const (printedYonedaEvaluationVertex x))
    (actualPointOvercategoryIdentity (imagePoint f x)) (by
      rw [actualPointOvercategoryIdentity_projection, SSet.const_comp, imageEvaluationVertex])

set_option backward.isDefEq.respectTransparency false in
private theorem identityCommaPoint_prism :
    lift (stdSimplex.isTerminalObj₀.from I ≫ identityCommaPoint f x) (𝟙 I) ≫ printedCommaShortSource f x (imageVertex f x) =
      identityBridge f x := by
  let q := identityCommaPoint f x
  let d := imageVertex f x
  let z : U.obj A _⦋0⦌ := ULift.up x
  let c := lift (commaProjection f d) (SSet.const z)
  have h : lift (stdSimplex.isTerminalObj₀.from I ≫ q) (𝟙 I) ≫ (c ▷ I) =
      lift (SSet.const (printedYonedaEvaluationVertex x, ULift.up x)) (𝟙 I) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
      have hq : q ≫ commaProjection f d = SSet.const (printedYonedaEvaluationVertex x) := pullback.lift_fst _ _ _
      dsimp only [c]
      rw [CartesianMonoidalCategory.comp_lift, Category.assoc, hq, SSet.comp_const, SSet.comp_const]
      rfl
    · simp
  change lift (stdSimplex.isTerminalObj₀.from I ≫ q) (𝟙 I) ≫ (c ▷ I) ≫ printedYonedaHomPrism f = _
  rw [← Category.assoc, h, identityBridge]

set_option backward.isDefEq.respectTransparency false in
/-- The zero endpoint of the actual bridge is the projection of the
literal source classifier point. -/
theorem identityBridge_source :
    stdSimplex.δ (1 : Fin 2) ≫ identityBridge f x =
      targetClassifierPoint x ≫ pointedSpacesProjection := by
  let q := identityCommaPoint f x
  let d := imageVertex f x
  have h : stdSimplex.δ (1 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from I ≫ q) (𝟙 I) = q ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 V), Category.id_comp]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.comp_id, SSet.ι₀_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
  rw [← identityCommaPoint_prism, ← Category.assoc, h, Category.assoc,
    printedCommaShortSource_zero]
  change q ≫ (commaProjection f d ≫ printedYonedaPresheaf x) =
    (printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x ≫
      pullback.fst pointedSpacesProjection (printedYonedaPresheaf x)) ≫ pointedSpacesProjection
  rw [← Category.assoc q, show q ≫ commaProjection f d = SSet.const (printedYonedaEvaluationVertex x)
    from pullback.lift_fst _ _ _]
  simp only [Category.assoc]
  rw [pullback.condition, reassoc_of% printedYonedaStrictToPullback_projection _,
    reassoc_of% printedYonedaStrictIdentity_projection _]

set_option backward.isDefEq.respectTransparency false in
/-- The one endpoint of the actual bridge is the projection of the
literal target classifier point. -/
theorem identityBridge_target :
    stdSimplex.δ (0 : Fin 2) ≫ identityBridge f x =
      targetClassifierPoint (imageVertex f x) ≫ pointedSpacesProjection := by
  let q := identityCommaPoint f x
  let d := imageVertex f x
  have h : stdSimplex.δ (0 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from I ≫ q) (𝟙 I) = q ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 V), Category.id_comp]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.comp_id, SSet.ι₁_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  rw [← identityCommaPoint_prism, ← Category.assoc, h, Category.assoc,
    printedCommaShortSource_one]
  have hq : q ≫ commaProjection f d = SSet.const (printedYonedaEvaluationVertex x) := pullback.lift_fst _ _ _
  rw [← Category.assoc q, ← Category.assoc q, hq, SSet.const_comp, imageEvaluationVertex]
  dsimp only [targetClassifierPoint]
  simp only [Category.assoc]
  rw [pullback.condition, reassoc_of% printedYonedaStrictToPullback_projection _,
    reassoc_of% printedYonedaStrictIdentity_projection _]

set_option backward.isDefEq.respectTransparency false in
/-- A lift from the specified source exists over the original bridge.
Identifying the terminal point is the remaining comparison. -/
theorem exists_identityBridge_sourceLift :
    ∃ l : I ⟶ pointedSpaces, l ≫ pointedSpacesProjection = identityBridge f x ∧
      stdSimplex.δ (1 : Fin 2) ≫ l = targetClassifierPoint x := by
  let p := pointedSpacesProjection.{u}
  let g := snd V I ≫ identityBridge f x
  have h : SSet.ι₀ ≫ g = targetClassifierPoint x ≫ p := by
    dsimp only [g]
    rw [SSet.ι₀_snd_assoc]
    exact (congrArg (· ≫ identityBridge f x) stdSimplex.δ_one_eq_const).symm.trans
      (identityBridge_source f x)
  let sq : CommSq (targetClassifierPoint x) (SSet.ι₀ : V ⟶ V ⊗ I) p g := ⟨h.symm⟩
  obtain ⟨L⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint V p
    leftFibrations_pointedSpacesProjection).sq_hasLift sq).exists_lift
  let j : I ⟶ V ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  refine ⟨j ≫ L.l, ?_, ?_⟩
  · change _ ≫ L.l ≫ p = _
    rw [L.fac_right]
    exact CartesianMonoidalCategory.lift_snd_assoc _ _ _ |>.trans (Category.id_comp _)
  · rw [← Category.assoc]
    have hj : stdSimplex.δ (1 : Fin 2) ≫ j = (SSet.ι₀ : V ⟶ V ⊗ I) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [j, SSet.ι₀_snd, stdSimplex.δ_one_eq_const]
    rw [hj, L.fac_left]

private abbrev targetValue := targetPointedFiber (imageVertex f x) (imageVertex f x)
private abbrev bridgeEnd := stdSimplex.δ (0 : Fin 2) ≫ identityBridge f x

set_option backward.isDefEq.respectTransparency false in
private theorem bridgeEnd_value :
    bridgeEnd f x = SSet.const
      ((printedYonedaPresheaf (imageVertex f x)).app (op ⦋0⦌) (imagePoint f x)) := by
  unfold bridgeEnd
  rw [identityBridge_target]
  simp only [targetClassifierPoint, Category.assoc]
  rw [pullback.condition, reassoc_of% printedYonedaStrictToPullback_projection _,
    reassoc_of% printedYonedaStrictIdentity_projection _, SSet.const_comp]

private def bridgeFiberPoint (m : V ⟶ pointedSpaces)
    (hm : m ≫ pointedSpacesProjection = bridgeEnd f x) : V ⟶ targetValue f x :=
  pullback.lift (𝟙 V) m (by rw [Category.id_comp, ← bridgeEnd_value, hm])

/-- Both points in the remaining equation lie in the actual value fiber
at the image of the original vertex. -/
def PrintedCommaBridgeTerminalClass : Prop :=
  ∃ (l : I ⟶ pointedSpaces) (hl : l ≫ pointedSpacesProjection = identityBridge f x),
    stdSimplex.δ (1 : Fin 2) ≫ l = targetClassifierPoint x ∧
    toKanHomotopyCategory.map (bridgeFiberPoint f x (stdSimplex.δ (0 : Fin 2) ≫ l)
      (by rw [Category.assoc, hl])) =
    toKanHomotopyCategory.map (bridgeFiberPoint f x (targetClassifierPoint (imageVertex f x))
      (identityBridge_target f x).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Equality of endpoint classes in the actual target fiber suffices.
A fiber homotopy becomes a second edge over a degenerate base edge. -/
theorem printedCommaIdentityBridgeLift_of_terminalClass (h : PrintedCommaBridgeTerminalClass f x) :
    PrintedCommaIdentityBridgeLift f x := by
  obtain ⟨l, hl, hl₀, he⟩ := h
  let : (targetValue f x).KanComplex := pointedSpaceFiber_kan _
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 he
  let j : I ⟶ V ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  let δ₀ := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let δ₁ := stdSimplex.δ.{u + 1} (1 : Fin 2)
  let i₀ : V ⟶ V ⊗ I := SSet.ι₀
  let i₁ : V ⟶ V ⊗ I := SSet.ι₁
  have hδ₀ : δ₀ ≫ j = i₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [j, δ₀, i₁, SSet.ι₁_snd, stdSimplex.δ_zero_eq_const]
  have hδ₁ : δ₁ ≫ j = i₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [j, δ₁, i₀, SSet.ι₀_snd, stdSimplex.δ_one_eq_const]
  let π := apexProjection (imageVertex f x) (imageVertex f x)
  let k := j ≫ H.h ≫ π
  have hk₀ : δ₁ ≫ k = δ₀ ≫ l := by
    dsimp only [k]
    rw [← Category.assoc, hδ₁, ← Category.assoc, H.h₀]
    exact pullback.lift_snd _ _ _
  have hk₁ : δ₀ ≫ k = targetClassifierPoint (imageVertex f x) := by
    dsimp only [k]
    rw [← Category.assoc, hδ₀, ← Category.assoc, H.h₁]
    exact pullback.lift_snd _ _ _
  let σ := stdSimplex.{u + 1}.map (SimplexCategory.σ (1 : Fin 2))
  let p := pointedSpacesProjection.{u}
  let g := identityBridge f x
  have d₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ δ₀ := by
    exact (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map
        (SimplexCategory.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))).trans
        (stdSimplex.map_comp _ _))
  have d₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = 𝟙 I :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2)))).trans
        (stdSimplex.map_id _))
  have d₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = 𝟙 I :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2)))).trans
        (stdSimplex.map_id _))
  have hk : k ≫ p = (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ g := by
    rw [d₀, Category.assoc]
    change (j ≫ H.h ≫ π) ≫ p = _ ≫ bridgeEnd f x
    simp only [Category.assoc]
    change j ≫ H.h ≫
      pullback.snd (SSet.const (X := V) _) p ≫ p = _
    rw [← pullback.condition]
    let q : V ⟶ spaces.{u} := SSet.const
      ((printedYonedaPresheaf (imageVertex f x)).app (op ⦋0⦌) (imagePoint f x))
    calc
      _ = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ q := by
        simp only [← Category.assoc]
        exact congrArg (· ≫ q) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      _ = _ := congrArg (_ ≫ ·) (bridgeEnd_value f x).symm
  let s := horn₂₁.isPushout.desc l k hk₀.symm
  let i := (horn.{u + 1} 2 1).ι
  have hi₀ : horn₂₁.ι₀₁ ≫ i = stdSimplex.δ (2 : Fin 3) := by simp [i]
  have hi₁ : horn₂₁.ι₁₂ ≫ i = stdSimplex.δ (0 : Fin 3) := by simp [i]
  let sq : CommSq s i p (σ ≫ g) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, horn₂₁.isPushout.inl_desc, hl, ← Category.assoc horn₂₁.ι₀₁, hi₀,
        ← Category.assoc, d₂, Category.id_comp]
    · rw [← Category.assoc, horn₂₁.isPushout.inr_desc, hk, ← Category.assoc horn₂₁.ι₁₂, hi₁,
        Category.assoc]⟩
  have hp : innerFibrations p := leftFibrations_le_innerFibrations p leftFibrations_pointedSpacesProjection
  obtain ⟨L⟩ := (((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide))
    p hp).sq_hasLift sq).exists_lift
  have hL₀ : stdSimplex.δ (2 : Fin 3) ≫ L.l = l := by
    rw [← hi₀, Category.assoc, L.fac_left, horn₂₁.isPushout.inl_desc]
  have hL₁ : stdSimplex.δ (0 : Fin 3) ≫ L.l = k := by
    rw [← hi₁, Category.assoc, L.fac_left, horn₂₁.isPushout.inr_desc]
  refine ⟨stdSimplex.δ (1 : Fin 3) ≫ L.l, ?_, ?_, ?_⟩
  · change _ ≫ L.l ≫ p = _
    rw [L.fac_right, ← Category.assoc, d₁, Category.id_comp]
  · rw [← Category.assoc]
    have hh : δ₁ ≫ stdSimplex.δ (1 : Fin 3) = δ₁ ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext t
      fin_cases t
      rfl
    rw [hh, Category.assoc, hL₀, hl₀]
  · rw [← Category.assoc]
    have hh : δ₀ ≫ stdSimplex.δ (1 : Fin 3) = δ₀ ≫ stdSimplex.δ (0 : Fin 3) := rfl
    rw [hh, Category.assoc, hL₁, hk₁]

/-- The terminal class equation is equivalent to the strict first-bridge
criterion used in the prescribed triangle. -/
theorem printedCommaIdentityBridgeLift_iff_terminalClass :
    PrintedCommaIdentityBridgeLift f x ↔ PrintedCommaBridgeTerminalClass f x := by
  refine ⟨?_, printedCommaIdentityBridgeLift_of_terminalClass f x⟩
  rintro ⟨l, hl, h₀, h₁⟩
  refine ⟨l, hl, h₀, ?_⟩
  apply congrArg toKanHomotopyCategory.map
  apply pullback.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (pullback.lift_snd _ _ _).trans (h₁.trans (pullback.lift_snd _ _ _).symm)

end
end HigherToposTheory.presheaves
