module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter2.HomotopicMorphisms

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualUnit
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits

/-!
# Strongly saturated classes along reflections

Tools for comparing strongly saturated classes (HTT Definition 5.5.4.5) of morphisms of an
∞-category `A` with those of a localization `L : A ⟶ B` with fully faithful right adjoint `R`.

- `LocalEquivalences.IsStronglySaturated.mem_iff_of_nonempty_iso`: membership in a strongly
  saturated class depends only on the isomorphism class in the homotopy category of `Fun(Δ¹, A)`.
- `LocalEquivalences.IsStronglySaturated.mem_iff_of_square`: two-out-of-three applied to the two
  triangles of a square.
- `LocalEquivalences.IsStronglySaturated.mem_iff_comp_of_unit`: if the components of a unit
  `𝟙 ⟶ L ≫ R` lie in `T`, then `f ∈ T` if and only if `f ≫ L ≫ R ∈ T` (unit naturality squares).
- `areHomotopic_comp_ihom_map_of_areHomotopic_id` and
  `areHomotopic_of_isColimitDiagram_of_areHomotopic_base`: the comparison of colimit diagrams in
  `B` (or in `Fun(Δ¹, B)`) with the images under `L` of colimit diagrams of `A`, using the counit
  homotopy `R ≫ L ≃ 𝟙`.
- `LocalEquivalences.IsStronglySaturated.preimage_of_reflection`: under these hypotheses the class
  `{g | g ≫ R ∈ T}` is strongly saturated, for every strongly saturated `T` with
  `f ∈ T ↔ f ≫ L ≫ R ∈ T`. This is a converse companion of HTT Remark 5.5.4.10
  (`LocalEquivalences.IsStronglySaturated.preimage`), where `R` need not preserve colimits.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

open LocalEquivalences (IsStronglySaturated)

theorem edgeOfArrowVertex_ihom_map_app {C D : SSet.{w}} (r : D ⟶ C)
    (v : ((ihom (Δ[1] : SSet.{w})).obj D) _⦋0⦌) :
    edgeOfArrowVertex (((ihom (Δ[1] : SSet.{w})).map r).app (op ⦋0⦌) v) =
      edgeOfArrowVertex v ≫ r := by
  unfold edgeOfArrowVertex
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]

theorem arrowVertex_ihom_map_app {C D : SSet.{w}} (p : C ⟶ D) (f : (Δ[1] : SSet.{w}) ⟶ C) :
    ((ihom (Δ[1] : SSet.{w})).map p).app (op ⦋0⦌) (arrowVertex f) = arrowVertex (f ≫ p) := by
  apply (show Function.Injective (edgeOfArrowVertex (C := D)) from
    fun a b h ↦ by rw [← arrowVertex_edgeOfArrowVertex a, h, arrowVertex_edgeOfArrowVertex])
  rw [edgeOfArrowVertex_ihom_map_app, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

/-- Membership in a strongly saturated class only depends on the isomorphism class in the homotopy
category of the arrow quasicategory. -/
theorem LocalEquivalences.IsStronglySaturated.mem_iff_of_nonempty_iso {C : SSet.{w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{w}) ⟶ C)} (hS : IsStronglySaturated.{w, u} S)
    {x y : ((ihom (Δ[1] : SSet.{w})).obj C) _⦋0⦌}
    (e : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    edgeOfArrowVertex x ∈ S ↔ edgeOfArrowVertex y ∈ S := by
  obtain ⟨e⟩ := e
  rw [← arrowVertex_edgeOfArrowVertex x, ← arrowVertex_edgeOfArrowVertex y] at e
  exact ⟨fun h ↦ hS.mem_of_isEdgeRetract ⟨Retract.ofIso e.symm⟩ h,
    fun h ↦ hS.mem_of_isEdgeRetract ⟨Retract.ofIso e⟩ h⟩

/-- Currying preserves and reflects homotopy of morphisms into a quasicategory. -/
theorem areHomotopic_curry_iff {K X C : SSet.{w}} [C.Quasicategory] (f g : K ⊗ X ⟶ C) :
    AreHomotopic (curry f) (curry g) ↔ AreHomotopic f g := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  rw [areHomotopic_iff_areLeftHomotopic (C := (ihom K).obj C), areHomotopic_iff_areLeftHomotopic]
  exact areLeftHomotopic_curry_iff f g

/-- If `φ` is homotopic to the identity, then postcomposition with `φ` on arrows is homotopic to
the identity on any diagram of arrows. -/
theorem areHomotopic_comp_ihom_map_of_areHomotopic_id {K B : SSet.{w}} [B.Quasicategory]
    {φ : B ⟶ B} (h : AreHomotopic φ (𝟙 B)) (d : K ⟶ (ihom (Δ[1] : SSet.{w})).obj B) :
    AreHomotopic (d ≫ (ihom (Δ[1] : SSet.{w})).map φ) d := by
  have h1 : d ≫ (ihom (Δ[1] : SSet.{w})).map φ = curry (uncurry d ≫ φ) := by
    rw [curry_natural_right, curry_uncurry]
  have h2 : d = curry (uncurry d ≫ 𝟙 B) := by rw [Category.comp_id, curry_uncurry]
  rw [h1]
  conv_rhs => rw [h2]
  exact (areHomotopic_curry_iff _ _).2 (h.comp_left _)

set_option backward.isDefEq.respectTransparency false in
/-- Two colimit diagrams whose base diagrams are homotopic are homotopic. -/
theorem areHomotopic_of_isColimitDiagram_of_areHomotopic_base {K X : SSet.{w}} [X.Quasicategory]
    {q₀ q₁ : simplicialRightCone K ⟶ X} (hq₀ : IsColimitDiagram q₀) (hq₁ : IsColimitDiagram q₁)
    (hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ q₀)
      (simplicialRightConeDiagram.app K ≫ q₁)) :
    AreHomotopic q₀ q₁ := by
  let : X.op.Quasicategory := quasicategory_op
  let p₀ : simplicialJoin (Δ[0] : SSet.{w}) K.op ⟶ X.op := oppositeCoconeDiagram (K := K) q₀
  let p₁ : simplicialJoin (Δ[0] : SSet.{w}) K.op ⟶ X.op := oppositeCoconeDiagram (K := K) q₁
  have hp₀ : IsLimitDiagram p₀ := (isColimitDiagram_iff_isLimitDiagram_opposite q₀).1 hq₀
  have hp₁ : IsLimitDiagram p₁ := (isColimitDiagram_iff_isLimitDiagram_opposite q₁).1 hq₁
  have hbaseOp : AreHomotopic (simplicialLeftConeDiagram.app K.op ≫ p₀)
      (simplicialLeftConeDiagram.app K.op ≫ p₁) := by
    change AreHomotopic (simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram q₀)
      (simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram q₁)
    rw [oppositeCoconeDiagram_restrict, oppositeCoconeDiagram_restrict]
    exact hbase.op
  have hOp : AreHomotopic p₀ p₁ :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hp₀ hp₁ hbaseOp
  have hOp' : AreHomotopic (SSet.opFunctor.map q₀) (SSet.opFunctor.map q₁) := by
    have h := hOp.comp_left (oppositeUnderJoinSimplexIso K ⦋0⦌).hom
    simpa only [p₀, p₁, oppositeCoconeDiagram, Iso.hom_inv_id_assoc] using h
  exact areHomotopic_of_op hOp'


/-- **Squares and two-out-of-three.** In a square `Δ¹ × Δ¹ ⟶ C` whose two vertical edges lie in a
strongly saturated class `S`, the two horizontal edges lie in `S` together. -/
theorem LocalEquivalences.IsStronglySaturated.mem_iff_of_square {C : SSet.{w}}
    {S : Set ((Δ[1] : SSet.{w}) ⟶ C)} (hS : IsStronglySaturated.{w, u} S)
    (sq : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C)
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq ∈ S) (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq ∈ S) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq ∈ S ↔ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq ∈ S := by
  let s₀ : (Δ[2] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 2 then 1 else 0,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
  let s₁ : (Δ[2] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 2 then 1 else 0,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
  have e₀₂ : stdSimplex.δ (2 : Fin 3) ≫ s₀ = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have e₀₀ : stdSimplex.δ (0 : Fin 3) ≫ s₀ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have e₁₂ : stdSimplex.δ (2 : Fin 3) ≫ s₁ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have e₁₀ : stdSimplex.δ (0 : Fin 3) ≫ s₁ = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ed : stdSimplex.δ (1 : Fin 3) ≫ s₀ = stdSimplex.δ (1 : Fin 3) ≫ s₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht₀ := hS.twoOfThree (s₀ ≫ sq)
  have ht₁ := hS.twoOfThree (s₁ ≫ sq)
  simp only [← Category.assoc, e₀₂, e₀₀] at ht₀
  simp only [← Category.assoc, e₁₂, e₁₀, ← ed] at ht₁
  exact ⟨fun h ↦ ht₁.2.1 h₀ (ht₀.1 h h₁), fun h ↦ ht₀.2.2 h₁ (ht₁.1 h₀ h)⟩

/-- **Unit squares.** If the components of a unit transformation `η : 𝟙 ⟶ L ≫ R` lie in a strongly
saturated class `S`, then an arrow `f` lies in `S` if and only if `f ≫ L ≫ R` does. -/
theorem LocalEquivalences.IsStronglySaturated.mem_iff_comp_of_unit {A B : SSet.{w}} {L : A ⟶ B} {R : B ⟶ A}
    (η : AdjunctionUnitTransformation L R)
    {S : Set ((Δ[1] : SSet.{w}) ⟶ A)} (hS : IsStronglySaturated.{w, u} S)
    (hη : ∀ x, SSet.yonedaEquiv.symm (η.component x).edge ∈ S) (f : (Δ[1] : SSet.{w}) ⟶ A) :
    f ∈ S ↔ f ≫ L ≫ R ∈ S := by
  let sq := f ▷ (Δ[1] : SSet.{w}) ≫ η.h
  have hv (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ sq =
      SSet.yonedaEquiv.symm (η.component (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge := by
    rw [η.component_yoneda]
    simp only [sq, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  have hh₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq = f := by
    have : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ f ▷ (Δ[1] : SSet.{w}) = f ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀, SSet.comp_const]
    rw [show sq = f ▷ (Δ[1] : SSet.{w}) ≫ η.h from rfl, ← Category.assoc, this, Category.assoc,
      η.h₀, Category.comp_id]
  have hh₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq = f ≫ L ≫ R := by
    have : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ f ▷ (Δ[1] : SSet.{w}) = f ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁, SSet.comp_const]
    rw [show sq = f ▷ (Δ[1] : SSet.{w}) ≫ η.h from rfl, ← Category.assoc, this, Category.assoc,
      η.h₁]
  have := hS.mem_iff_of_square sq (by rw [hv]; exact hη _) (by rw [hv]; exact hη _)
  rwa [hh₀, hh₁] at this

/-- Admitting an inverse depends only on the underlying edge. -/
theorem nonempty_invStruct_of_edge_eq {X : SSet.{w}} {a b a' b' : X _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (h : e.edge = e'.edge) (he : Nonempty e.InvStruct) :
    Nonempty e'.InvStruct := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- The components of the unit of a localization are inverted by the localization. -/
theorem AdjunctionUnitTransformation.component_mem_invertedArrows {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (x : X _⦋0⦌) : SSet.yonedaEquiv.symm (η.component x).edge ∈ invertedArrows L := by
  refine nonempty_invStruct_of_edge_eq ?_ (η.component_map_invStruct hη hG x)
  change L.app _ (η.component x).edge = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (η.component x).edge ≫ L)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem small_horn₂₀ : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{w}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{w}).Subcomplex).ι).app (op d)) :=
    (mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{w}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{w}).obj (op d)) := Finite.of_injective _ h
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem colimitConeApex_comp_app {K C D : SSet.{w}} (q : simplicialRightCone K ⟶ C) (G : C ⟶ D) :
    colimitConeApex (q ≫ G) = G.app (op ⦋0⦌) (colimitConeApex q) := by
  show SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{w}) ≫ q ≫ G) =
    G.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{w}) ≫ q))
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
theorem app_simplicialRightConeVertex {K C : SSet.{w}} (q : simplicialRightCone K ⟶ C) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex K) = colimitConeApex q := by
  show _ = SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{w}) ≫ q)
  rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Strong saturation transfers along a reflection.** Let `L : A ⟶ B` preserve small colimits,
with `R : B ⟶ A` such that `R ≫ L` is homotopic to the identity, where `A` and `B` admit small
colimits. If `T` is a strongly saturated class of morphisms of `A` such that `f ∈ T` if and only if
`f ≫ L ≫ R ∈ T`, then the morphisms `g` of `B` with `g ≫ R ∈ T` form a strongly saturated class. -/
theorem LocalEquivalences.IsStronglySaturated.preimage_of_reflection {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {L : A ⟶ B} {R : B ⟶ A}
    (hA : PresheafAmbient.AdmitsSmallColimits.{u} A) (hB : PresheafAmbient.AdmitsSmallColimits.{u} B)
    (hL : PresheafAmbient.PreservesSmallColimits.{u} L) (hε : AreHomotopic (R ≫ L) (𝟙 B))
    {T : Set ((Δ[1] : SSet.{w}) ⟶ A)} (hT : IsStronglySaturated.{w, u} T)
    (hU : ∀ f, f ∈ T ↔ f ≫ L ≫ R ∈ T) :
    IsStronglySaturated.{w, u} ((· ≫ R) ⁻¹' T) where
  pushout {s} hs h0 := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{w}) := small_horn₂₀
    let q := arrowCoherentPushoutSquare s
    obtain ⟨p, hp, hpc⟩ := hA (K := (Λ[2, 0] : SSet.{w}))
      ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{w}) ≫ q) ≫ R)
    have hpL : IsColimitDiagram (p ≫ L) := hL p hpc
    have hhom : AreHomotopic (p ≫ L) q := by
      refine areHomotopic_of_isColimitDiagram_of_areHomotopic_base hpL hs ?_
      rw [← Category.assoc, hp, Category.assoc]
      simpa only [Category.comp_id] using
        hε.comp_left (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{w}) ≫ q)
    let Θ : simplicialJoin (Λ[2, 0] : SSet.{w}) (Δ[0] : SSet.{w}) ≅ (Δ[1] : SSet.{w}) ⊗ Δ[1] :=
      fiberCofiberSquareShapeIso.symm ≪≫ cospanConeProductIso ≪≫ β_ _ _
    have hΘ (F : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj A) :
        arrowCoherentPushoutSquare F = Θ.hom ≫ uncurry F := by
      rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
      rfl
    have hΘB (F : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj B) :
        arrowCoherentPushoutSquare F = Θ.hom ≫ uncurry F := by
      rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
      rfl
    let F' := curry (Θ.inv ≫ p)
    have hF' : arrowCoherentPushoutSquare F' = p := by
      rw [hΘ, uncurry_curry, Iso.hom_inv_id_assoc]
    have hFF : AreHomotopic (F' ≫ (ihom (Δ[1] : SSet.{w})).map L) s := by
      have h1 : F' ≫ (ihom (Δ[1] : SSet.{w})).map L = curry (Θ.inv ≫ p ≫ L) := by
        rw [← Category.assoc, curry_natural_right]
      have h2 : s = curry (Θ.inv ≫ q) := by
        rw [show q = Θ.hom ≫ uncurry s from hΘB s, Iso.inv_hom_id_assoc, curry_uncurry]
      rw [h1, h2]
      exact (areHomotopic_curry_iff _ _).2 (hhom.comp_left Θ.inv)
    have key (i : Fin 2) :
        edgeOfArrowVertex (F'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫ L ≫ R ∈ T ↔
          edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫ R ∈ T := by
      have := hT.mem_iff_of_nonempty_iso
        ((hFF.comp_right ((ihom (Δ[1] : SSet.{w})).map R)).nonempty_iso_app
          (stdSimplex.obj₀Equiv.symm i))
      simpa only [NatTrans.comp_app_apply, edgeOfArrowVertex_ihom_map_app, Category.assoc]
        using this
    have hF₀ : edgeOfArrowVertex (F'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ T :=
      (hU _).2 ((key 0).2 h0)
    have hF₁ := hT.pushout (s := F') (by rw [hF']; exact hpc) hF₀
    exact (key 1).1 ((hU _).1 hF₁)
  colimit {K q} hK hq h0 := by
    let : FunctorToTypes.Small.{u} K := hK
    let d : K ⟶ (ihom (Δ[1] : SSet.{w})).obj A :=
      simplicialRightConeDiagram.app K ≫ q ≫ (ihom (Δ[1] : SSet.{w})).map R
    obtain ⟨p, hp, hpc⟩ := exists_colimitDiagram_functorSimplicialSet d
      (fun x ↦ hA (K := K) (d ≫ evalAtVertex x A))
    change simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj A at p
    have hpL := isColimitDiagram_postcomp_arrows L hA hB hL hpc
    have hbase : AreHomotopic
        (simplicialRightConeDiagram.app K ≫ p ≫ (ihom (Δ[1] : SSet.{w})).map L)
        (simplicialRightConeDiagram.app K ≫ q) := by
      rw [← Category.assoc, hp]
      have := areHomotopic_comp_ihom_map_of_areHomotopic_id hε (simplicialRightConeDiagram.app K ≫ q)
      simpa only [d, Functor.map_comp, Category.assoc] using this
    obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hpL hq hbase
    have e' := (SSet.mapHomotopyCategory ((ihom (Δ[1] : SSet.{w})).map R)).mapIso e
    have hP : edgeOfArrowVertex (p.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ T := by
      refine hT.colimit hK hpc fun x ↦ ?_
      rw [hp]
      simp only [d, NatTrans.comp_app_apply, edgeOfArrowVertex_ihom_map_app]
      exact h0 x
    rw [(hU _), app_simplicialRightConeVertex] at hP
    have := (hT.mem_iff_of_nonempty_iso ⟨e'⟩).1 (by
      change edgeOfArrowVertex (((ihom (Δ[1] : SSet.{w})).map R).app (op ⦋0⦌)
        (colimitConeApex (p ≫ (ihom (Δ[1] : SSet.{w})).map L))) ∈ T
      rw [colimitConeApex_comp_app, edgeOfArrowVertex_ihom_map_app, edgeOfArrowVertex_ihom_map_app,
        Category.assoc]
      exact hP)
    change edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≫ R ∈ T
    rw [app_simplicialRightConeVertex, ← edgeOfArrowVertex_ihom_map_app]
    exact this
  twoOfThree s := by
    simpa only [Set.mem_preimage, Category.assoc] using hT.twoOfThree (s ≫ R)

/-- A morphism inverted by `L₀` is inverted by `L₀ ≫ L`. -/
theorem invertedArrows_subset_invertedArrows_comp {A B D : SSet.{w}} (L₀ : A ⟶ B) (L : B ⟶ D) :
    invertedArrows L₀ ⊆ invertedArrows (L₀ ≫ L) := by
  intro f ⟨i⟩
  refine nonempty_invStruct_of_edge_eq ?_ ⟨i.map L⟩
  change L.app _ (SSet.yonedaEquiv (f ≫ L₀)) = SSet.yonedaEquiv (f ≫ L₀ ≫ L)
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]

/-- The target of a localization of a quasicategory with finite limits has finite limits. -/
theorem IsQuasicategoryLeftAdjoint.exists_isInfinityLimit_target {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hX : ∀ (K : SSet.{w}) [K.Finite] (p : K ⟶ X), ∃ c, IsInfinityLimit p c)
    (K : SSet.{w}) [K.Finite] (p : K ⟶ Y) : ∃ c, IsInfinityLimit p c := by
  obtain ⟨q, hq, hlim⟩ := ReflectiveTargetLimits.exists_target_limit hAdj hG (fun b ↦ by
    obtain ⟨c, hc⟩ := hX K b
    exact ⟨_, (simplicialOvercategoryVertexEquiv b c).property,
      (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩) p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩


end HigherToposTheory

end
