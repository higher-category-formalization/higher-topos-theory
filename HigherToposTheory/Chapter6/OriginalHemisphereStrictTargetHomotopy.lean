module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetDescent

/-!
# Strict target homotopy in the initial slice and target fat-cone transport

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Because the
right-homotopy inverse to `strictTargetComparison p q i` is taken in the slice
`Over X`, the left homotopy between `strictBoundaryRestriction p q i` and
`m_eq ≫ strictTargetComparison p q i` fixes the last-vertex projection to `X`
across the entire `coherentIso`. Lifting this varying target probe into
`fatHemisphereTarget (chartArrow J e₀) i` keeps its evaluation in
`fatBoundaryBase (chartArrow J e₀)` constant at `a₀`, yielding an explicit
`HemisphereChartPrism` in `fatHemisphereTargetInSlice (chartArrow J e₀) i`
from the literal strict hemisphere restriction to the constant-upper strict
probe of `m_eq`, together with target fat-cone transport along `(W, V)`.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section FatTargetTransport

variable {C : SSet.{u}} [C.Quasicategory] {x₀ y₀ x y : C _⦋0⦌}

private abbrev tgtPt := (Δ[0] : SSet.{u})
private abbrev tgtEdge := (Δ[1] : SSet.{u})
private abbrev tgtInterval := SSet.coherentIso.{u}

private abbrev equatorLastEdge (i : ℕ) : tgtEdge ⟶ Equator.{u} i ⊗ tgtEdge :=
  edgeParameter ≫ (SSet.const (boundaryLastVertex i) ▷ tgtEdge)

private theorem equatorLastEdge_snd (i : ℕ) : equatorLastEdge.{u} i ≫ snd _ _ = 𝟙 tgtEdge := by
  simp [equatorLastEdge, edgeParameter]

omit [C.Quasicategory] in
private theorem fatTargetCylinderEvaluation_cone
    (e : Edge x y) (i : ℕ) (l : tgtPt ⟶ fatOvercategory (cylinderDiagram e (Equator i))) :
    (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) tgtPt
      (l ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i)))).val =
        fatJoin.map (𝟙 tgtPt) (equatorLastEdge i) ≫
          (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) tgtPt l).val := by
  rw [fatCylinderEvaluation, fatCylinderRestrict, fatRestrict_comp, fatRestrict_probe]

set_option maxHeartbeats 1200000 in
/-- Transport the equator cylinder and upper-hemisphere cone of any fat target
point `w₀ : Δ[0] ⟶ fatHemisphereTarget e₀ i` together along `(W, V)`. -/
theorem exists_fatTargetTransport (e₀ : Edge x₀ y₀) (i : ℕ)
    (w₀ : tgtPt ⟶ fatHemisphereTarget e₀ i)
    (W : tgtEdge ⊗ tgtInterval ⟶ C)
    (hW₀ : transportEnd tgtEdge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (V : fatJoin tgtPt tgtEdge ⊗ tgtInterval ⟶ C)
    (hVbase : (fatJoinInr tgtPt tgtEdge ▷ tgtInterval) ≫ V = W)
    (hV₀ : transportEnd (fatJoin tgtPt tgtEdge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) tgtPt
        (w₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val) :
    ∃ (A : fatJoin tgtPt (Equator i ⊗ tgtEdge) ⊗ tgtInterval ⟶ C)
      (B : fatJoin tgtPt (Upper i) ⊗ tgtInterval ⟶ C),
      transportEnd _ SSet.coherentIso.x₀ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) tgtPt
          (w₀ ≫ fatTargetEquator e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ B =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Upper i ⟶ C) tgtPt
          (w₀ ≫ fatTargetUpper e₀ i)).val ∧
      (fatJoin.map (𝟙 tgtPt) (equatorLastEdge i) ▷ tgtInterval) ≫ A = V ∧
      (fatJoin.map (𝟙 tgtPt) (equatorUpper i) ▷ tgtInterval) ≫ B =
        (fatJoin.map (𝟙 tgtPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ tgtEdge) ▷ tgtInterval) ≫ A ∧
      (fatJoinInr tgtPt (Equator i ⊗ tgtEdge) ▷ tgtInterval) ≫ A =
        (snd (Equator i) tgtEdge ▷ tgtInterval) ≫ W ∧
      (fatJoinInr tgtPt (Upper i) ▷ tgtInterval) ≫ B =
        ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
          tgtInterval) ≫ W := by
  let K := Equator.{u} i ⊗ tgtEdge
  let j := equatorLastEdge.{u} i
  let R := Upper.{u} i
  let z : Equator.{u} i ⟶ K := SSet.ι₁
  let A₀ := (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) tgtPt
    (w₀ ≫ fatTargetEquator e₀ i)).val
  let B₀ := (fatOvercategoryHomEquiv (SSet.const y₀ : R ⟶ C) tgtPt
    (w₀ ≫ fatTargetUpper e₀ i)).val
  let D := (snd (Equator i) tgtEdge ▷ tgtInterval) ≫ W
  let E := ((SSet.stdSimplex.isTerminalObj₀.from R ≫ stdSimplex.δ (0 : Fin 2)) ▷ tgtInterval) ≫ W
  have h₀A : fatJoinInr tgtPt K ≫ A₀ = cylinderDiagram e₀ (Equator i) :=
    (fatOvercategoryHomEquiv _ _ _).property
  have h₀B : fatJoinInr tgtPt R ≫ B₀ = SSet.const y₀ :=
    (fatOvercategoryHomEquiv _ _ _).property
  let : Mono j := mono_of_mono_fac (equatorLastEdge_snd i)
  have hd : transportEnd K SSet.coherentIso.x₀ ≫ D = fatJoinInr tgtPt K ≫ A₀ := by
    dsimp only [D]
    rw [transportEnd_natural_assoc, hW₀, h₀A]
    rfl
  have hs : transportEnd (fatJoin tgtPt tgtEdge) SSet.coherentIso.x₀ ≫ V =
      fatJoin.map (𝟙 tgtPt) j ≫ A₀ := by
    rw [hV₀]
    exact fatTargetCylinderEvaluation_cone e₀ i (w₀ ≫ fatTargetEquator e₀ i)
  have hj : (fatJoinInr tgtPt tgtEdge ▷ tgtInterval) ≫ V = (j ▷ tgtInterval) ≫ D := by
    dsimp only [D, j]
    rw [hVbase, ← comp_whiskerRight_assoc, equatorLastEdge_snd, id_whiskerRight, Category.id_comp]
  obtain ⟨A, A₀', Ab, Aj⟩ := exists_fatConeTransport (A := tgtEdge) (K := K) j A₀ D V hd hs hj
  let V' := (fatJoin.map (𝟙 tgtPt) z ▷ tgtInterval) ≫ A
  have hz : z ≫ snd (Equator i) tgtEdge =
      stdSimplex.isTerminalObj₀.from (Equator i) ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hbase' : (fatJoinInr tgtPt (Equator i) ▷ tgtInterval) ≫ V' =
      (equatorUpper i ▷ tgtInterval) ≫ E := by
    dsimp only [V', E]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Ab]
    dsimp only [D]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hz, ← Category.assoc]
    congr 2
  have h₀c : fatJoin.map (𝟙 tgtPt) (equatorUpper i) ≫ B₀ = fatJoin.map (𝟙 tgtPt) z ≫ A₀ := by
    have hh : (w₀ ≫ fatTargetUpper e₀ i) ≫ equatorUp (y := y₀) i =
        (w₀ ≫ fatTargetEquator e₀ i) ≫ fatCylinderTop e₀ (Equator i) := by
      simp only [Category.assoc]
      exact congrArg (w₀ ≫ ·) (pullback.condition (f := equatorUp (y := y₀) i)
        (g := fatCylinderTop e₀ (Equator i)))
    have h := congrArg (fun m ↦ (fatOvercategoryHomEquiv (SSet.const y₀ : Equator i ⟶ C) tgtPt m).val) hh
    simpa only [equatorUp, fatCylinderTop, fatRestrict_probe] using h
  let : Mono (equatorUpper.{u} i) := inferInstance
  obtain ⟨B, B₀', Bb, Bj⟩ := exists_fatConeTransport (equatorUpper i) B₀ E V'
    (by dsimp only [E]; rw [transportEnd_natural_assoc, hW₀, Category.assoc,
      e₀.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const, h₀B])
    (by dsimp only [V']; rw [transportEnd_natural_assoc, A₀', h₀c]) hbase'
  exact ⟨A, B, A₀', B₀', Aj, Bj, Ab, Bb⟩

set_option maxHeartbeats 1200000 in
/-- Assemble the terminal face of `exists_fatTargetTransport` as a slice point
`w : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i`. -/
theorem exists_fatTargetTransport_atIdentity (e₀ : Edge x₀ y₀) (e : Edge x y) (i : ℕ)
    (w₀ : tgtPt ⟶ fatHemisphereTarget e₀ i) (a : (boundarySlice e) _⦋0⦌)
    (W : tgtEdge ⊗ tgtInterval ⟶ C)
    (hW₀ : transportEnd tgtEdge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (hW₁ : transportEnd tgtEdge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    (V : fatJoin tgtPt tgtEdge ⊗ tgtInterval ⟶ C)
    (hVbase : (fatJoinInr tgtPt tgtEdge ▷ tgtInterval) ≫ V = W)
    (hV₀ : transportEnd (fatJoin tgtPt tgtEdge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) tgtPt
        (w₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val)
    (hV₁ : transportEnd (fatJoin tgtPt tgtEdge) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) tgtPt
        (pointClass a ≫ fatBoundaryBaseMap e)).val) :
    ∃ (A : fatJoin tgtPt (Equator i ⊗ tgtEdge) ⊗ tgtInterval ⟶ C)
      (B : fatJoin tgtPt (Upper i) ⊗ tgtInterval ⟶ C)
      (w : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i),
      transportEnd _ SSet.coherentIso.x₀ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) tgtPt
          (w₀ ≫ fatTargetEquator e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ B =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Upper i ⟶ C) tgtPt
          (w₀ ≫ fatTargetUpper e₀ i)).val ∧
      (fatJoin.map (𝟙 tgtPt) (equatorLastEdge i) ▷ tgtInterval) ≫ A = V ∧
      (fatJoin.map (𝟙 tgtPt) (equatorUpper i) ▷ tgtInterval) ≫ B =
        (fatJoin.map (𝟙 tgtPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ tgtEdge) ▷ tgtInterval) ≫ A ∧
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) tgtPt
        (w.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ A ∧
      (fatOvercategoryHomEquiv (SSet.const y : Upper i ⟶ C) tgtPt
        (w.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ B := by
  let K := Equator.{u} i ⊗ tgtEdge
  let R := Upper.{u} i
  obtain ⟨A, B, A₀, B₀, Aj, Bj, Ab, Bb⟩ := exists_fatTargetTransport e₀ i w₀ W hW₀ V hVbase hV₀
  let A₁ := transportEnd (fatJoin tgtPt K) SSet.coherentIso.x₁ ≫ A
  let B₁ := transportEnd (fatJoin tgtPt R) SSet.coherentIso.x₁ ≫ B
  have Ab₁ : fatJoinInr tgtPt K ≫ A₁ = cylinderDiagram e (Equator i) := by
    dsimp only [A₁]
    rw [← transportEnd_natural_assoc, Ab, transportEnd_natural_assoc, hW₁]
    rfl
  have Bb₁ : fatJoinInr tgtPt R ≫ B₁ = SSet.const y := by
    dsimp only [B₁]
    rw [← transportEnd_natural_assoc, Bb, transportEnd_natural_assoc, hW₁, Category.assoc,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let eq₁ := (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) tgtPt).symm ⟨A₁, Ab₁⟩
  let up₁ := (fatOvercategoryHomEquiv (SSet.const y : R ⟶ C) tgtPt).symm ⟨B₁, Bb₁⟩
  have heq₁ : (fatOvercategoryHomEquiv _ _ eq₁).val = A₁ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hup₁ : (fatOvercategoryHomEquiv _ _ up₁).val = B₁ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcompat : up₁ ≫ equatorUp i = eq₁ ≫ fatCylinderTop e (Equator i) := by
    apply (fatOvercategoryHomEquiv (SSet.const y : Equator i ⟶ C) tgtPt).injective
    apply Subtype.ext
    rw [equatorUp, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hup₁, heq₁]
    dsimp only [A₁, B₁]
    rw [← transportEnd_natural_assoc, ← transportEnd_natural_assoc, Bj]
  have heval : eq₁ ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i)) =
      pointClass a ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) tgtPt).injective
    apply Subtype.ext
    rw [fatTargetCylinderEvaluation_cone, heq₁, ← hV₁]
    dsimp only [A₁]
    rw [← transportEnd_natural_assoc, Aj]
  let tgt := pullback.lift up₁ eq₁ hcompat
  have htgt : tgt ≫ fatHemisphereTargetEvaluation e i = pointClass a ≫ fatBoundaryBaseMap e := by
    rw [fatHemisphereTargetEvaluation, ← Category.assoc, pullback.lift_snd]
    exact heval
  let w := liftToClassifierPullback (fatBoundaryBaseMap e) (Over.mk (pointClass a))
    (Over.mk (fatHemisphereTargetEvaluation e i)) tgt htgt
  have hw : w.left = pullback.lift tgt (pointClass a) htgt := rfl
  have hwe : w.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i = eq₁ := by
    rw [hw]
    change pullback.lift tgt (pointClass a) htgt ≫ pullback.fst _ _ ≫ pullback.snd _ _ = eq₁
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  have hwu : w.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i = up₁ := by
    rw [hw]
    change pullback.lift tgt (pointClass a) htgt ≫ pullback.fst _ _ ≫ pullback.fst _ _ = up₁
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  exact ⟨A, B, w, A₀, B₀, Aj, Bj, by rw [hwe]; exact heq₁, by rw [hwu]; exact hup₁⟩

end FatTargetTransport

section StrictTargetHomotopy

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev uliftSSet := SSet.uliftFunctor.{u+1,u}

private theorem strictEnrichedFamily_param {Z T₁ T₂ K : SSet.{u}} {A U : Over Z}
    (j : T₁ ⟶ T₂)
    (g : K ⊗ (A.left ⊗ T₂) ⟶ U.left)
    (hg : g ≫ U.hom = snd K (A.left ⊗ T₂) ≫ fst A.left T₂ ≫ A.hom) :
    (j ▷ K) ≫ strictEnrichedFamily g hg =
      strictEnrichedFamily ((K ◁ (A.left ◁ j)) ≫ g)
        (by rw [Category.assoc, hg, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  unfold strictEnrichedFamily
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app]
  simp only [Over.homMk_left, familyReorder]
  have hz : SSet.yonedaEquiv.symm ((j ▷ K).app n z) =
      SSet.yonedaEquiv.symm z ≫ (j ▷ K) :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  have hcomm : (A.left ◁ (SSet.yonedaEquiv.symm z ≫ (j ▷ K))) ≫
      (α_ A.left T₂ K).inv ≫ (β_ (A.left ⊗ T₂) K).hom =
      (A.left ◁ SSet.yonedaEquiv.symm z) ≫ (α_ A.left T₁ K).inv ≫
        (β_ (A.left ⊗ T₁) K).hom ≫ (K ◁ (A.left ◁ j)) := by
    rw [whiskerLeft_comp_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  rw [hz]
  simpa only [Category.assoc] using congrArg (· ≫ g) hcomm

private theorem liftEnrichedFamily_param {T₁ T₂ K H : SSet.{u}} {K' : SSet.{u+1}}
    (d : uliftSSet.obj K ≅ K') (j : T₁ ⟶ T₂) (m : T₂ ⊗ K ⟶ H) :
    (uliftSSet.map j ▷ K') ≫ liftEnrichedFamily d m =
      liftEnrichedFamily d ((j ▷ K) ≫ m) := by
  have hw : (uliftSSet.map j ▷ K') ≫ (uliftSSet.obj T₂ ◁ d.inv) =
      (uliftSSet.obj T₁ ◁ d.inv) ≫ (uliftSSet.map j ▷ uliftSSet.obj K) :=
    whisker_exchange (uliftSSet.map j) d.inv
  unfold liftEnrichedFamily
  change (uliftSSet.map j ▷ K') ≫ (uliftSSet.obj T₂ ◁ d.inv) ≫
    Functor.LaxMonoidal.μ uliftSSet T₂ K ≫ uliftSSet.map m = _
  rw [reassoc_of% hw]
  have hμ := Functor.LaxMonoidal.μ_natural uliftSSet j (𝟙 K)
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at hμ
  rw [reassoc_of% hμ, ← Functor.map_comp]
  rfl

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]

omit [Fibration p] [Fibration q] in
/-- Evaluating the strict equator family at `boundaryLastVertex i` recovers
the source-slice projection of the strict target object. -/
theorem strictEquatorFamily_last {T : SSet.{u}} (i : ℕ)
    (k : T ⟶ liftedEquatorOver p q i) :
    ((SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ▷ T) ≫
        strictEquatorFamily p q i k =
      snd (Δ[0] : SSet.{u}) T ≫ k ≫ liftedEquatorOverLastEvaluation p q i ≫
        pointCotensorNatIso.hom.app X := by
  let bpt : (Δ[0] : SSet.{u}) ⟶ Equator i := SSet.const (boundaryLastVertex i)
  change (bpt ▷ T) ≫ strictEquatorFamily p q i k = _
  rw [strictEquatorFamily, ← uncurry_familyRestrict, liftedEquatorOverLastEvaluation, pointEvaluation]
  let k' := k ≫ pullback.fst ((ihom (Equator i)).map p)
    (pullback.fst ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
      (pre (equatorUpper i)).app Y) ≫ (pre bpt).app X
  change uncurry k' = snd (Δ[0] : SSet.{u}) T ≫ k' ≫ pointCotensorNatIso.hom.app X
  conv_lhs => rw [← Category.comp_id k', uncurry_natural_left]
  have h : constantFamily (Δ[0] : SSet.{u}) X = 𝟙 _ := by
    have h₀ : SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [constantFamily, h₀, pre_id, NatTrans.id_app]
  rw [show uncurry (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X)) =
      snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj X) ≫ pointCotensorNatIso.hom.app X by
    rw [← h, uncurry_constantFamily]]
  simp only [whiskerLeft_snd_assoc]

theorem strictEquatorEnriched_compatible (A : KanSlice Z) {T : SSet.{u}} (i : ℕ)
    (k : A.val.left ⊗ T ⟶ liftedEquatorOver p q i)
    (hk : k ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom) :
    (T ◁ equatorUpper i) ≫ strictUpperEnriched p q A i k hk =
      strictEquatorEnriched p q A i k hk ≫
        strictEnrichedPostcompose A.val (boundaryChartMap p q) := by
  unfold strictUpperEnriched strictEquatorEnriched
  rw [strictEnrichedFamily_restrict, strictEnrichedFamily_postcompose]
  apply strictEnrichedFamily_congr
  exact (strictEquatorFamily_compatible p q i k).symm

omit [Fibration p] [Fibration q] in
private theorem strictEquatorFamily_precomp {T₁ T₂ : SSet.{u}} (i : ℕ)
    (f : T₁ ⟶ T₂) (k : T₂ ⟶ liftedEquatorOver p q i) :
    (Equator i ◁ f) ≫ strictEquatorFamily p q i k =
      strictEquatorFamily p q i (f ≫ k) := by
  simp only [strictEquatorFamily, Category.assoc, uncurry_natural_left]

omit [Fibration p] [Fibration q] in
private theorem strictUpperFamily_precomp {T₁ T₂ : SSet.{u}} (i : ℕ)
    (f : T₁ ⟶ T₂) (k : T₂ ⟶ liftedEquatorOver p q i) :
    (Upper i ◁ f) ≫ strictUpperFamily p q i k =
      strictUpperFamily p q i (f ≫ k) := by
  simp only [strictUpperFamily, Category.assoc, uncurry_natural_left]

private theorem coherentHemisphereTarget_evaluation
    {V : SmallSimplicialCategory.{u+1}} {A B C : V} {D T : SSet.{u+1}}
    (J : simplicialNerveFunctor.obj V ⟶ D) (e : CoherentNerveEdge B C) (i : ℕ)
    (l' : T ⊗ Equator i ⟶ (A ⟶[SSet.{u+1}] B))
    (g' : T ⊗ Upper i ⟶ (A ⟶[SSet.{u+1}] C))
    (w' : (T ◁ equatorUpper i) ≫ g' =
      l' ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e))) :
    coherentHemisphereTarget J e i l' g' w' ≫ fatHemisphereTargetEvaluation (chartArrow J e) i =
      coherentLiftClassifier J e ((T ◁ SSet.const (boundaryLastVertex i)) ≫ l') ≫
        fatRestrict edgeParameter
          (by rw [cylinderDiagram, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) := by
  rw [fatHemisphereTargetEvaluation, ← Category.assoc, coherentHemisphereTarget,
    pullback.lift_snd, fatCylinderEvaluation, ← Category.assoc, coherentLiftClassifier_restrict]

private theorem equatorLastUniverseIso (i : ℕ) :
    uliftSSet.map (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} i) ≫
        (equatorUniverseIso i).hom =
      (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ SSet.const (boundaryLastVertex i) :=
  equatorUniverseIso_lastVertex i

set_option maxHeartbeats 2200000 in
/-- In the initial chart slice `boundarySlice (chartArrow J e₀)` at `a₀`,
the strict hemisphere restriction `s₀_slice ≫ fatHemisphereRestrictionInSlice e₀ i`
is joined by a `HemisphereChartPrism` to the constant-upper strict target
probe `w_eq` of `m_eq ≫ strictTargetComparison p q i`, for arbitrary `i : ℕ`
without terminality. -/
theorem exists_strictTargetPrism_inInitialSlice
    [Y.KanComplex] [Z.KanComplex]
    {D : SSet.{u+1}} [D.Quasicategory] (J : nerve Z ⟶ D) (i : ℕ) :
    let Aₛ := strictHemisphereSource p q i
    let Bₛ := strictHemisphereTarget p q i
    let Eₛ := strictEvaluatedEquator p i
    let A₀ := universalSource p q i
    let e_ch := strictSliceNerveEdge (boundaryChartMap p q)
    let e₀ := chartArrow J e_ch
    ∃ (m_eq : Aₛ.val ⟶ Eₛ.val)
      (a₀ : (boundarySlice e₀) _⦋0⦌)
      (s₀ : Over.mk (pointClass a₀) ⟶ fatHemisphereSourceInSlice e₀ i)
      (w_eq : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i),
      let k₁ := fst A₀.val.left (Δ[0] : SSet.{u}) ≫
        (m_eq ≫ (strictTargetComparison p q i : Eₛ.val ⟶ Bₛ.val)).left
      let hk₁ : k₁ ≫ strictEquatorBase p q i = fst _ _ ≫ A₀.val.hom := by
        dsimp only [k₁]
        have hw : (m_eq ≫ (strictTargetComparison p q i : Eₛ.val ⟶ Bₛ.val)).left ≫ Bₛ.val.hom =
            Aₛ.val.hom := Over.w (m_eq ≫ (strictTargetComparison p q i : Eₛ.val ⟶ Bₛ.val))
        change fst _ _ ≫ ((m_eq ≫ (strictTargetComparison p q i : Eₛ.val ⟶ Bₛ.val)).left ≫
          Bₛ.val.hom) ≫ p ≫ q = _
        rw [hw]
        rfl
      strictHemisphereLastPoint p q i J a₀ ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
        HomotopyCategory.homMk (strictRestrictionEdge p q i) ∧
      strictEquatorFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        uncurry (m_eq.left ≫ pullback.fst ((ihom (Equator i)).map p)
          (constantFamily (Equator i) Y)) ∧
      strictUpperFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        snd (Upper i) Aₛ.val.left ≫ m_eq.left ≫ normalizedBase p (Equator i) ∧
      w_eq.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i =
        coherentLiftClassifier (A := A₀) J e_ch
          ((pointRelabel ▷ Equator.{u+1} i) ≫
            liftEnrichedFamily (equatorUniverseIso i)
              (strictEquatorEnriched p q A₀ i k₁ hk₁)) ∧
      w_eq.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i =
        coherentFamilyClassifier (A := A₀) (C := midBoundaryObj q) J
          ((pointRelabel ▷ Upper.{u+1} i) ≫
            liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
              (strictUpperEnriched p q A₀ i k₁ hk₁)) ∧
      (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
          fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i =
        strictEquatorCoordinate p q i J ∧
      (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
          fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i =
        strictUpperCoordinate p q i J ∧
      s₀.left ≫ fatSourceUnbased e₀ i ≫ fatSourceSphere e₀ i =
        coherentFamilyClassifier (A := A₀) (C := midBoundaryObj q) J
          ((pointRelabel ▷ Sphere.{u+1} i) ≫
            liftEnrichedFamily (equatorUniverseIso (i + 1))
              (strictSphereEnriched p q A₀ i (fst A₀.val.left (Δ[0] : SSet.{u})) rfl)) ∧
      Nonempty (HemisphereChartPrism (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i) w_eq) := by
  intro Aₛ Bₛ Eₛ A₀ e_ch e₀
  have bifibrant {W : SSet.{u}} (K : KanSlice W) : IsCofibrant K.val ∧ IsFibrant K.val :=
    (overBifibrant_iff K.val.hom).2 ⟨(isCofibrant_iff _).2
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), K.property⟩
  obtain ⟨hcA, hfA⟩ := bifibrant Aₛ
  obtain ⟨hcE, hfE⟩ := bifibrant Eₛ
  obtain ⟨hcB, hfB⟩ := bifibrant Bₛ
  let j_cmp : Eₛ.val ⟶ Bₛ.val := strictTargetComparison p q i
  let r_str : Aₛ.val ⟶ Bₛ.val := strictBoundaryRestriction p q i
  have : WeakEquivalence j_cmp.left := strictTargetComparison_weakEquivalence p q i
  have : WeakEquivalence j_cmp := (weakEquivalences_over_iff _ _).2 inferInstance
  obtain ⟨inv_j, _, hinv_j⟩ := RightHomotopyClass.whitehead j_cmp
  let m_eq : Aₛ.val ⟶ Eₛ.val := r_str ≫ inv_j
  have hr : RightHomotopyRel r_str (m_eq ≫ j_cmp) := by
    simpa only [m_eq, Category.comp_id, Category.assoc] using hinv_j.symm.precomp r_str
  have := overCoherentCylinder_good Aₛ.val
  let H := hr.leftHomotopy (overCoherentCylinder Aₛ.val)
  have h₀ : endInclusion Aₛ.val.left coherentIso.x₀ ≫ H.h.left = r_str.left :=
    congrArg Over.Hom.left H.h₀
  have h₁ : endInclusion Aₛ.val.left coherentIso.x₁ ≫ H.h.left = (m_eq ≫ j_cmp).left :=
    congrArg Over.Hom.left H.h₁
  have hbaseX : H.h.left ≫ Bₛ.val.hom = fst Aₛ.val.left coherentIso.{u} ≫ Aₛ.val.hom :=
    Over.w H.h
  have hclass : HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
      HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
      HomotopyCategory.homMk (strictRestrictionEdge p q i) := by
    change HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
      HomotopyCategory.homMk (strictSliceEdge j_cmp) =
      HomotopyCategory.homMk (strictSliceEdge r_str)
    rw [strictSliceEdge_eq_of_cylinder (m := r_str) (n := m_eq ≫ j_cmp) H.h.left h₀ h₁ hbaseX]
    change ordinaryPointHom (strictOrdinaryArrow m_eq) ≫
      ordinaryPointHom (strictOrdinaryArrow j_cmp) =
      ordinaryPointHom (strictOrdinaryArrow (m_eq ≫ j_cmp))
    rw [ordinaryPointHom_comp]
    congr 1
    dsimp only [strictOrdinaryArrow]
    rw [strictSmallArrow_comp m_eq j_cmp,
      Functor.map_comp _ (strictSmallArrow m_eq) (strictSmallArrow j_cmp)]
  obtain ⟨hEqFam, hUpFam⟩ := strictTargetComparison_families p q i m_eq.left
  -- Obtain the strict identity source point in slice over `a₀`
  let m₀ := fst A₀.val.left (Δ[0] : SSet.{u})
  have hm₀ : m₀ ≫ strictSphereBase p q i = fst _ _ ≫ A₀.val.hom := rfl
  obtain ⟨w_src, w_tgt₀, b_pt, s_pt, t_pt, hb_pt, hs_pt, ht_pt, hst_pt⟩ :=
    exists_strictHemispherePointInSlice p q J A₀ i m₀ hm₀
  let a₀ : (boundarySlice e₀) _⦋0⦌ := SSet.yonedaEquiv b_pt
  have ha₀_pt : pointClass a₀ = b_pt := by
    change SSet.const (SSet.yonedaEquiv b_pt) = b_pt
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have ha₀ : strictHemisphereLastPoint p q i J a₀ := by
    unfold strictHemisphereLastPoint
    dsimp only
    rw [ha₀_pt]
    exact hb_pt
  let iso_base : Over.mk (pointClass a₀) ⟶ Over.mk b_pt :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact ha₀_pt.symm)
  let s₀ : Over.mk (pointClass a₀) ⟶ fatHemisphereSourceInSlice e₀ i := iso_base ≫ s_pt
  -- Build the varying coherent target probe over `T = coherentIso.{u}`
  let k : A₀.val.left ⊗ coherentIso.{u} ⟶ liftedEquatorOver p q i := H.h.left
  have hk : k ≫ strictEquatorBase p q i = fst _ _ ≫ A₀.val.hom := by
    change H.h.left ≫ Bₛ.val.hom ≫ p ≫ q = (fst _ _ ≫ Aₛ.val.hom) ≫ p ≫ q
    rw [← Category.assoc, hbaseX]
  let l_H := liftEnrichedFamily (equatorUniverseIso i) (strictEquatorEnriched p q A₀ i k hk)
  let g_H := liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌) (strictUpperEnriched p q A₀ i k hk)
  have w_H : (uliftSSet.obj coherentIso.{u} ◁ equatorUpper i) ≫ g_H =
      l_H ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _ e_ch)) := by
    dsimp only [l_H, g_H]
    rw [liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_upper i),
      strictEquatorEnriched_compatible, liftEnrichedFamily, liftEnrichedFamily,
      Functor.map_comp, Category.assoc, Category.assoc, liftEnrichedPostcompose]
  let Φ : uliftSSet.obj coherentIso.{u} ⟶ fatHemisphereTarget e₀ i :=
    coherentHemisphereTarget J e_ch i l_H g_H w_H
  -- Show Φ has constant evaluation equal to `pointClass a₀ ≫ fatBoundaryBaseMap e₀`
  let π_T : uliftSSet.obj coherentIso.{u} ⟶ (Δ[0] : SSet.{u+1}) :=
    stdSimplex.isTerminalObj₀.from _
  have hlast_eq : (uliftSSet.obj coherentIso.{u} ◁ SSet.const (boundaryLastVertex i)) ≫ l_H =
      ((π_T ≫ pointRelabel) ▷ (Δ[0] : SSet.{u+1})) ≫
        liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌)
          (strictLastEnriched p q A₀ i m₀ hm₀) := by
    dsimp only [l_H]
    rw [liftEnrichedFamily_restrict _ _ _ _ (equatorLastUniverseIso i)]
    have hπ : π_T ≫ pointRelabel = uliftSSet.map (stdSimplex.isTerminalObj₀.from coherentIso.{u}) := by
      apply (cancel_mono (uliftStdIso.{u,u+1} ⦋0⦌).hom).1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hπ, liftEnrichedFamily_param]
    apply congrArg (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌))
    unfold strictEquatorEnriched strictLastEnriched
    rw [strictEnrichedFamily_restrict, strictEnrichedFamily_param]
    apply strictEnrichedFamily_congr
    rw [strictEquatorFamily_last]
    change snd (Δ[0] : SSet.{u}) (Aₛ.val.left ⊗ coherentIso.{u}) ≫ (H.h.left ≫ Bₛ.val.hom) =
      ((Δ[0] : SSet.{u}) ◁ (Aₛ.val.left ◁ stdSimplex.isTerminalObj₀.from coherentIso.{u})) ≫
        snd (Δ[0] : SSet.{u}) (Aₛ.val.left ⊗ (Δ[0] : SSet.{u})) ≫
          fst Aₛ.val.left (Δ[0] : SSet.{u}) ≫ Aₛ.val.hom
    rw [hbaseX, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
  have hΦ_eval : Φ ≫ fatHemisphereTargetEvaluation e₀ i =
      π_T ≫ pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    dsimp only [Φ]
    rw [coherentHemisphereTarget_evaluation, hlast_eq, ← jointLift_parameter,
      Category.assoc π_T pointRelabel, jointLift_parameter, Category.assoc π_T]
    apply congrArg (π_T ≫ ·)
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) (Δ[0] : SSet.{u+1})).injective
    apply Subtype.ext
    rw [fatRestrict_probe, ha₀_pt, hb_pt, coherentLiftClassifier, Equiv.apply_symm_apply]
  let R := fatHemisphereTargetInSlice e₀ i
  let Φ_slice : uliftSSet.obj coherentIso.{u} ⟶ R.left :=
    pullback.lift Φ (π_T ≫ pointClass a₀) (by rw [Category.assoc]; exact hΦ_eval)
  have hΦ_slice_hom : Φ_slice ≫ R.hom = π_T ≫ pointClass a₀ := pullback.lift_snd _ _ _
  -- Specialize Φ at any endpoint `x : coherentIso.{u} _⦋0⦌`
  have eval_Φ (x : coherentIso.{u} _⦋0⦌) (lx : Aₛ.val ⟶ Bₛ.val)
      (hx : endInclusion Aₛ.val.left x ≫ H.h.left = lx.left) :
      let kx := fst A₀.val.left (Δ[0] : SSet.{u}) ≫ lx.left
      let hkx : kx ≫ strictEquatorBase p q i = fst _ _ ≫ A₀.val.hom := by
        dsimp only [kx]
        have hwx : lx.left ≫ Bₛ.val.hom = Aₛ.val.hom := Over.w lx
        change fst _ _ ≫ (lx.left ≫ Bₛ.val.hom) ≫ p ≫ q = _
        rw [hwx]
        rfl
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u}) ≫ Φ ≫
          fatTargetEquator e₀ i =
        coherentLiftClassifier (A := A₀) J e_ch
          ((pointRelabel ▷ Equator.{u+1} i) ≫
            liftEnrichedFamily (equatorUniverseIso i)
              (strictEquatorEnriched p q A₀ i kx hkx)) ∧
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u}) ≫ Φ ≫
          fatTargetUpper e₀ i =
        coherentFamilyClassifier (A := A₀) (C := midBoundaryObj q) J
          ((pointRelabel ▷ Upper.{u+1} i) ≫
            liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
              (strictUpperEnriched p q A₀ i kx hkx)) := by
    intro kx hkx
    have hpt : (SSet.const (ULift.up x) : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u}) =
        pointRelabel ≫ uliftSSet.map (SSet.const x) := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro y
      rfl
    have hsub : (A₀.val.left ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})) ≫ k = kx := by
      have he : (A₀.val.left ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})) =
          fst A₀.val.left (Δ[0] : SSet.{u}) ≫ endInclusion Aₛ.val.left x := by
        apply CartesianMonoidalCategory.hom_ext
        · change (Aₛ.val.left ◁ SSet.const x) ≫ fst _ _ =
            fst Aₛ.val.left (Δ[0] : SSet.{u}) ≫ (endInclusion Aₛ.val.left x ≫ fst _ _)
          rw [lift_fst, Category.comp_id, whiskerLeft_fst]
        · change (Aₛ.val.left ◁ SSet.const x) ≫ snd _ _ =
            fst Aₛ.val.left (Δ[0] : SSet.{u}) ≫ (endInclusion Aₛ.val.left x ≫ snd _ _)
          rw [lift_snd, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
      rw [he, Category.assoc, show k = H.h.left from rfl, hx]
    constructor
    · dsimp only [Φ, coherentHemisphereTarget, fatTargetEquator]
      rw [pullback.lift_snd, hpt, jointLift_parameter, comp_whiskerRight_assoc,
        liftEnrichedFamily_param]
      congr 3
      unfold strictEquatorEnriched
      rw [strictEnrichedFamily_param]
      apply strictEnrichedFamily_congr
      rw [strictEquatorFamily_precomp, hsub]
    · dsimp only [Φ, coherentHemisphereTarget, fatTargetUpper]
      rw [pullback.lift_fst, hpt, jointFamily_parameter, comp_whiskerRight_assoc,
        liftEnrichedFamily_param]
      congr 3
      unfold strictUpperEnriched
      rw [strictEnrichedFamily_param]
      apply strictEnrichedFamily_congr
      erw [strictUpperFamily_precomp, hsub]
  -- Define `w_eq` as the `x₁` specialization of `Φ_slice`
  let pt₁ : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u} := SSet.const (ULift.up coherentIso.x₁)
  let pt₀ : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u} := SSet.const (ULift.up coherentIso.x₀)
  have hπ_pt (pt : (Δ[0] : SSet.{u+1}) ⟶ uliftSSet.obj coherentIso.{u}) : pt ≫ π_T = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let w_eq : Over.mk (pointClass a₀) ⟶ R :=
    Over.homMk (pt₁ ≫ Φ_slice) (by
      change (pt₁ ≫ Φ_slice) ≫ R.hom = pointClass a₀
      rw [Category.assoc, hΦ_slice_hom, ← Category.assoc, hπ_pt, Category.id_comp])
  have hs₀_restr : (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left = pt₀ ≫ Φ_slice := by
    obtain ⟨h0_eq, h0_up⟩ := eval_Φ coherentIso.x₀ r_str h₀
    have hΦ_fst : pt₀ ≫ Φ_slice ≫ pullback.fst _ _ = pt₀ ≫ Φ := by
      rw [show Φ_slice ≫ pullback.fst _ _ = Φ from pullback.lift_fst _ _ _]
    apply pullback.hom_ext
    · rw [Category.assoc pt₀ Φ_slice, hΦ_fst]
      change ((iso_base ≫ s_pt) ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
        pullback.fst _ _ = pt₀ ≫ Φ
      rw [Category.assoc, hst_pt]
      change (𝟙 _ ≫ t_pt.left) ≫ pullback.fst _ _ = pt₀ ≫ Φ
      rw [Category.id_comp, ht_pt]
      apply pullback.hom_ext
      · change _ = pt₀ ≫ Φ ≫ fatTargetUpper e₀ i
        rw [h0_up, coherentHemisphereTarget, pullback.lift_fst]
      · change _ = pt₀ ≫ Φ ≫ fatTargetEquator e₀ i
        rw [h0_eq, coherentHemisphereTarget, pullback.lift_snd]
    · change (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫ R.hom = (pt₀ ≫ Φ_slice) ≫ R.hom
      rw [Over.w (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i), Category.assoc, hΦ_slice_hom,
        ← Category.assoc, hπ_pt, Category.id_comp]
      rfl
  -- Convert `Φ_slice` along `uliftSSet.obj coherentIso.{u}` into a `HemisphereChartPrism`
  have hR_rf := classifierTarget_rightFibrations e₀ i
  let : (Δ[0] : SSet.{u+1}).KanComplex := kanComplex_standardPoint
  let : (pullback R.hom (pointClass a₀)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hR_rf _
  let Φ_fib : uliftSSet.obj coherentIso.{u} ⟶ pullback R.hom (pointClass a₀) :=
    pullback.lift Φ_slice π_T hΦ_slice_hom
  let uliftEdge {a b : coherentIso.{u} _⦋0⦌} (ed : Edge a b) :
      Edge (X := uliftSSet.obj coherentIso.{u}) (ULift.up a) (ULift.up b) :=
    ⟨ULift.up ed.edge, congrArg ULift.up ed.src_eq, congrArg ULift.up ed.tgt_eq⟩
  let uliftComp {a b c : coherentIso.{u} _⦋0⦌} {ed₁ : Edge a b} {ed₂ : Edge b c} {ed₃ : Edge a c}
      (tr : Edge.CompStruct ed₁ ed₂ ed₃) :
      Edge.CompStruct (uliftEdge ed₁) (uliftEdge ed₂) (uliftEdge ed₃) :=
    ⟨ULift.up tr.simplex, congrArg ULift.up tr.d₂, congrArg ULift.up tr.d₀, congrArg ULift.up tr.d₁⟩
  let invS := coherentIso.invStructHom.{u}
  have hid_map (x : coherentIso.{u} _⦋0⦌) :
      (uliftEdge (Edge.id x)).map Φ_fib =
        Edge.id (Φ_fib.app (op ⦋0⦌) (ULift.up x)) := by
    have hu : uliftEdge (Edge.id x) =
        Edge.id (X := uliftSSet.obj coherentIso.{u}) (ULift.up x) := Edge.ext rfl
    rw [hu]
    apply Edge.ext
    exact ConcreteCategory.congr_hom
      (Φ_fib.naturality (SimplexCategory.σ (0 : Fin 1)).op)
      (ULift.up x : (uliftSSet.obj coherentIso.{u}) _⦋0⦌)
  have hid₀ := hid_map coherentIso.x₀
  have hid₁ := hid_map coherentIso.x₁
  let mapEdge := (uliftEdge coherentIso.hom.{u}).map Φ_fib
  let mapInv : mapEdge.InvStruct :=
    ⟨(uliftEdge invS.inv).map Φ_fib,
      hid₀ ▸ (uliftComp invS.homInvId).map Φ_fib,
      hid₁ ▸ (uliftComp invS.invHomId).map Φ_fib⟩
  let : IsIso (HomotopyCategory.homMk mapEdge) :=
    (isIso_homMk_iff_nonempty_invStruct mapEdge).2 ⟨mapInv⟩
  let iso_fib : HomotopyCategory.mk (Φ_fib.app _ (ULift.up coherentIso.x₀)) ≅
      HomotopyCategory.mk (Φ_fib.app _ (ULift.up coherentIso.x₁)) :=
    asIso (HomotopyCategory.homMk mapEdge)
  obtain ⟨L_prism, hL₀, hL₁⟩ := exists_coherentIso_of_isomorphic_vertices iso_fib
  let W_map : (Δ[0] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ R.left :=
    snd _ _ ≫ L_prism ≫ pullback.fst _ _
  have hEnd (v : coherentIso.{u+1} _⦋0⦌) (x : coherentIso.{u} _⦋0⦌)
      (l : Over.mk (pointClass a₀) ⟶ R)
      (hl : l.left = SSet.const (ULift.up x) ≫ Φ_slice)
      (hv : L_prism.app (op ⦋0⦌) v = Φ_fib.app (op ⦋0⦌) (ULift.up x)) :
      endInclusion (Δ[0] : SSet.{u+1}) v ≫ W_map = l.left := by
    have hconst : (SSet.const v : (Δ[0] : SSet.{u+1}) ⟶ coherentIso.{u+1}) ≫ L_prism =
        SSet.const (ULift.up x) ≫ Φ_fib := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hv
    rw [show W_map = snd _ _ ≫ L_prism ≫ pullback.fst _ _ from rfl, lift_snd_assoc,
      reassoc_of% hconst, pullback.lift_fst, hl]
  have hprism : Nonempty (HemisphereChartPrism (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i) w_eq) := by
    refine ⟨⟨W_map, hEnd _ _ _ hs₀_restr hL₀, hEnd _ _ _ rfl hL₁, ?_⟩⟩
    have he : snd (Δ[0] : SSet.{u+1}) coherentIso.{u+1} ≫ L_prism ≫ pullback.snd R.hom (pointClass a₀) =
        fst (Δ[0] : SSet.{u+1}) coherentIso.{u+1} :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    change snd _ _ ≫ L_prism ≫ (pullback.fst R.hom (pointClass a₀) ≫ R.hom) =
      fst _ _ ≫ pointClass a₀
    rw [pullback.condition]
    exact (reassoc_of% he) _
  obtain ⟨h1_eq, h1_up⟩ := eval_Φ coherentIso.x₁ (m_eq ≫ j_cmp) h₁
  obtain ⟨h0_eq, h0_up⟩ := eval_Φ coherentIso.x₀ r_str h₀
  have hΦ_unb : Φ_slice ≫ fatTargetUnbased e₀ i = Φ := pullback.lift_fst _ _ _
  refine ⟨m_eq, a₀, s₀, w_eq, ha₀, hclass, hEqFam, hUpFam, ?_, ?_, ?_, ?_, ?_, hprism⟩
  · change (pt₁ ≫ Φ_slice) ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i = _
    rw [Category.assoc, ← Category.assoc Φ_slice, hΦ_unb]
    exact h1_eq
  · change (pt₁ ≫ Φ_slice) ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i = _
    rw [Category.assoc, ← Category.assoc Φ_slice, hΦ_unb]
    exact h1_up
  · rw [hs₀_restr, Category.assoc, ← Category.assoc Φ_slice, hΦ_unb]
    exact h0_eq
  · rw [hs₀_restr, Category.assoc, ← Category.assoc Φ_slice, hΦ_unb]
    exact h0_up
  · change (𝟙 _ ≫ s_pt.left) ≫ pullback.fst _ _ ≫ fatSourceSphere e₀ i = _
    rw [Category.id_comp, ← Category.assoc, hs_pt, coherentHemisphereSource, fatSourceSphere,
      pullback.lift_fst]

end StrictTargetHomotopy

section AmbientTargetTransport

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison
open BifibrantSliceNerve KanAmbientComparison

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
attribute [local instance] liftedModelCategory

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3000000 in
/-- Transport both the strict identity source point `s₀` and the constant-upper
strict target probe `w_eq₀` (joined to `s₀ ≫ fatHemisphereRestrictionInSlice e₀ i`
by a `HemisphereChartPrism` over `a₀`) along the same retained Cartesian
cylinder `(W, V)` of `R : CommonKanTriangle f g h`, for arbitrary degree
`i : ℕ` without terminality. -/
theorem CommonKanTriangle.exists_originalConstantUpperTargetTransport
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    [(modelObject R.Y).KanComplex] [(modelObject R.Z).KanComplex]
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let D := pointSlice spaces.{u} z
    ∃ (m_eq : (strictHemisphereSource p q i).val ⟶ (strictEvaluatedEquator p i).val)
      (a₀ : (boundarySlice e₀) _⦋0⦌)
      (s₀ : Over.mk (pointClass a₀) ⟶ fatHemisphereSourceInSlice e₀ i)
      (w_eq₀ : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
      (w_eq₁ : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
      (W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ D)
      (V : fatJoin (Δ[0] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ D)
      (A_eq : fatJoin (Δ[0] : SSet.{u+1}) (Equator i ⊗ (Δ[1] : SSet.{u+1})) ⊗ coherentIso.{u+1} ⟶ D)
      (B_eq : fatJoin (Δ[0] : SSet.{u+1}) (Upper i) ⊗ coherentIso.{u+1} ⟶ D),
      strictHemisphereLastPoint p q i CZ a₀ ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
        HomotopyCategory.homMk (strictRestrictionEdge p q i) ∧
      strictEquatorFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        uncurry (m_eq.left ≫ pullback.fst ((ihom (Equator i)).map p)
          (constantFamily (Equator i) (modelObject R.Y))) ∧
      strictUpperFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        snd (Upper i) (strictHemisphereSource p q i).val.left ≫
          m_eq.left ≫ normalizedBase p (Equator i) ∧
      Nonempty (HemisphereChartPrism (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i) w_eq₀) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)) ∧
      (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W ∧
      (fatJoin.map (𝟙 _) (equatorLastEdge i) ▷ coherentIso.{u+1}) ≫ A_eq = V ∧
      (fatJoin.map (𝟙 _) (equatorUpper i) ▷ coherentIso.{u+1}) ≫ B_eq =
        (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷
          coherentIso.{u+1}) ≫ A_eq ∧
      transportEnd _ coherentIso.x₀ ≫ A_eq =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) _
          (w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val ∧
      transportEnd _ coherentIso.x₀ ≫ B_eq =
        (fatOvercategoryHomEquiv _ _
          (w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val ∧
      transportEnd _ coherentIso.x₁ ≫ A_eq =
        (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _
          (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val ∧
      transportEnd _ coherentIso.x₁ ≫ B_eq =
        (fatOvercategoryHomEquiv _ _
          (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val := by
  intro hp hq p q CZ e₀ e a D
  obtain ⟨m_eq, a₀, s₀, w_eq₀, ha₀, hclass, hEqFam, hUpFam, _, _, _, _, _, hprism₀⟩ :=
    exists_strictTargetPrism_inInitialSlice p q CZ i
  have hs₀_eval : (s₀.left ≫ fatSourceUnbased e₀ i) ≫ fatHemisphereSourceEvaluation e₀ i =
      pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e₀) (Over.w s₀)
  have hw₀_eval : (w_eq₀.left ≫ fatTargetUnbased e₀ i) ≫ fatHemisphereTargetEvaluation e₀ i =
      pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e₀) (Over.w w_eq₀)
  obtain ⟨_, W, V, _, _, _, _, _, _, _, _, hW₀, hW₁, hVbase, hV₀, hV₁, _, _, _, _,
    _, _, _, _, _⟩ :=
    R.exists_originalHemisphereFatTransport_retainedCylinder σ i F Hc hHc J' hJ'
      (s₀.left ≫ fatSourceUnbased e₀ i) a₀ hs₀_eval ha₀
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  obtain ⟨s_inv, hs_final, _⟩ := R.exists_originalHemisphereInvertibleTransport σ i F Hc hHc J' hJ'
  obtain ⟨A_eq, B_eq, w_eq₁, hA₀, hB₀, hAj, hBj, hA₁, hB₁⟩ :=
    exists_fatTargetTransport_atIdentity e₀ e i (w_eq₀.left ≫ fatTargetUnbased e₀ i) a
      W (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hVbase
      (hV₀.trans (by rw [hs₀_eval, hw₀_eval])) hV₁
  exact ⟨m_eq, a₀, s₀, w_eq₀, s_inv, w_eq₁, W, V, A_eq, B_eq, ha₀, hclass, hEqFam, hUpFam,
    hprism₀, hs_final, hVbase, hAj, hBj, hA₀, hB₀, hA₁.symm, hB₁.symm⟩

end AmbientTargetTransport

end

end HigherToposTheory.RelativeHomotopyBoundary
