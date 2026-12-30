module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeActionComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyEquivalenceTransport
import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
import all HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeSphereCoordinates
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereCoordinates
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction

section
open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
theorem fibrationTest {x y : spaces.{u} _⦋0⦌} (f : Edge x y) :
    ∃ (x' y' : spaces.{u} _⦋0⦌) (f' : Edge x' y') (H : Δ[1] ⊗ Δ[1] ⟶ spaces.{u}),
      IsEquivalenceCylinder H ∧ SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm f.edge ∧
      SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm f'.edge ∧ ComponentThird f' := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let g : X ⟶ Y := spacesHom f
  have hg : spacesEdgeOfHom g = f := spacesEdgeOfHom_spacesHom f
  -- Factor `g.hom : X.obj ⟶ Y.obj` as a trivial cofibration `fac.i` followed by a Kan fibration `fac.p`.
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let fac := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) g.hom
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  let : Fibration fac.p := (SSet.modelCategoryQuillen.fibration_iff fac.p).2 fac.hp
  let : fac.Z.KanComplex := isFibrant_of_fibration fac.p
  let M : KanCat.{u} := KanCat.of fac.Z
  let j : X ⟶ M := ObjectProperty.homMk fac.i
  let p : M ⟶ Y := ObjectProperty.homMk fac.p
  have hjp : j ≫ p = g := by ext1; exact fac.fac
  have hWeakJ : WeakEquivalence fac.i :=
    (HomotopicalAlgebra.weakEquivalence_iff fac.i).2 fac.hi.2
  have hIsoJ : IsIso (homMk (spacesEdgeOfHom j)) := by
    have h1 := isIso_homMk_spacesEdge fac.i ((weakEquivalence_iff fac.i).1 hWeakJ)
    exact isIso_homMk_of_edge_eq (spacesEdge fac.i) (spacesEdgeOfHom j)
      (congrArg Edge.edge (spacesEdge_eq_spacesEdgeOfHom fac.i)) h1
  have hComp : homMk f ≫ homMk (Edge.id (spaces.vertexEquiv.symm Y)) =
      homMk (spacesEdgeOfHom j) ≫ homMk (spacesEdgeOfHom p) := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, ← hg, ← hjp]
    exact (HomotopyCategory.homMk_comp_homMk (spacesCompStruct j p)).symm
  obtain ⟨H, hH₀', hHt', hHb', hH₁'⟩ :=
    DisjointCoproductPullback.exists_square_of_commuting_edges f (spacesEdgeOfHom j)
      (Edge.id (spaces.vertexEquiv.symm Y)) (spacesEdgeOfHom p) hComp
  have hSideEqs :
      (DisjointCoproductPullback.upperSide = (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.bottomSide = (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.leftSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1}))) ∧
      (DisjointCoproductPullback.rightSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1}))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl))
  have hH₀ : SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm f.edge := hSideEqs.1 ▸ hH₀'
  have hH₁ : SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge := hSideEqs.2.1 ▸ hH₁'
  have hHt : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom j).edge := hSideEqs.2.2.1 ▸ hHt'
  have hHb : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
      SSet.yonedaEquiv.symm (Edge.id (spaces.vertexEquiv.symm Y)).edge := hSideEqs.2.2.2 ▸ hHb'
  have hHEq : IsEquivalenceCylinder H := by
    rw [isEquivalenceCylinder_iff]
    intro v
    generalize h : stdSimplex.obj₀Equiv v = k
    fin_cases k
    · have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
        change stdSimplex.obj₀Equiv v = 0 at h
        rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have hE : cylinderEdge H (stdSimplex.obj₀Equiv.symm 0) = (spacesEdgeOfHom j).edge := by
        dsimp only [cylinderEdge]; rw [hHt, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (spacesEdgeOfHom j) _ (by rw [Edge.mk'_edge, hE]) hIsoJ
    · have hv : v = stdSimplex.obj₀Equiv.symm 1 := by
        change stdSimplex.obj₀Equiv v = 1 at h
        rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have hE : cylinderEdge H (stdSimplex.obj₀Equiv.symm 1) =
          (Edge.id (spaces.vertexEquiv.symm Y)).edge := by
        dsimp only [cylinderEdge]; rw [hHb, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (Edge.id (spaces.vertexEquiv.symm Y)) _ (by rw [Edge.mk'_edge, hE])
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
  let : Fibration p.hom := ‹Fibration fac.p›
  exact ⟨_, _, spacesEdgeOfHom p, H, hHEq, hH₀, hH₁, componentThird_fibration p⟩
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.EquivalenceCylinderBoundaryReduction
private theorem replaceEdge {x y x' y' : spaces.{u} _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (ht : ComponentThird e') : ComponentThird e := by
  have h₀ : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  have h₁ : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  subst x' y'
  have : e = e' := by ext; exact h
  exact this.symm ▸ ht

theorem extendTest {C : SSet.{u+1}} {x y : C _⦋0⦌} (e : Edge x y)
    [Mono (SSet.yonedaEquiv.symm e.edge)] (F : C ⟶ spaces.{u}) :
    ∃ H : C ⊗ Δ[1] ⟶ spaces.{u}, IsEquivalenceCylinder H ∧ SSet.ι₀ ≫ H = F ∧
      ComponentThird (e.map (SSet.ι₁ ≫ H)) ∧
      ∀ {K : SSet.{u+1}} (q : simplicialLeftCone K ⟶ C),
        IsLimitDiagram (q ≫ F) → IsLimitDiagram (q ≫ SSet.ι₁ ≫ H) := by
  obtain ⟨_,_,f,J,hJ,h₀,h₁,ht⟩ := fibrationTest (e.map F)
  have he (G : C ⟶ spaces.{u}) :
      SSet.yonedaEquiv.symm (e.map G).edge = SSet.yonedaEquiv.symm e.edge ≫ G := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain ⟨H,hH₀,hHJ,hi⟩ := exists_equivalenceCylinder_extension_of_mono
    (SSet.yonedaEquiv.symm e.edge) F J (h₀.trans (he F)) ((isIso_homMk_iff_nonempty_invStruct _).1 hJ)
  have hH : IsEquivalenceCylinder H := (isIso_homMk_iff_nonempty_invStruct _).2 hi
  refine ⟨H,hH,hH₀,replaceEdge _ f ?_ ht,?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [he, ← SSet.ι₁_comp_assoc,hHJ,h₁]
  · intro K q hq
    have h : IsEquivalenceCylinder ((q ▷ Δ[1]) ≫ H) := by
      apply (isEquivalenceCylinder_iff _).2
      intro a
      rw [cylinderEdge_whiskerRight]
      exact (isEquivalenceCylinder_iff H).1 hH _
    rw [← SSet.ι₁_comp_assoc]
    apply (limitDiagram_iff_of_equivalenceCylinder _ h).1
    rwa [SSet.ι₀_comp_assoc,hH₀]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open CategoryTheory.MorphismProperty
theorem edgeCover {C : SSet.{u+1}} [C.Quasicategory]
    (P : ∀ {x y : C _⦋0⦌}, Edge x y → Prop)
    (step : ∀ {D : SSet.{u+1}} [D.Quasicategory] (p : D ⟶ C), trivialKanFibrations p →
      ∀ {a b : D _⦋0⦌} (d : Edge a b), Mono (SSet.yonedaEquiv.symm d.edge) → P (d.map p))
    {x y : C _⦋0⦌} (e : Edge x y) : P e := by
  let R := MorphismProperty.factorizationData (monomorphisms SSet.{u+1}) trivialKanFibrations
    (SSet.yonedaEquiv.symm e.edge)
  let d := Edge.mk' (SSet.yonedaEquiv R.i)
  have hm : Mono (SSet.yonedaEquiv.symm d.edge) := by
    rw [show d.edge = SSet.yonedaEquiv R.i from rfl, Equiv.symm_apply_apply]
    exact R.hi
  have he : (d.map R.p).edge = e.edge := by
    change R.p.app (op ⦋1⦌) (SSet.yonedaEquiv R.i) = e.edge
    rw [← SSet.yonedaEquiv_comp, R.fac, Equiv.apply_symm_apply]
  let : InnerFibration R.p := (isRightFibration_of_trivialKanFibrations R.hp).innerFibration
  let : R.Z.Quasicategory := quasicategory_of_innerFibration R.p
  have transfer {a b : C _⦋0⦌} (g : Edge a b) (h : g.edge = e.edge) (hg : P g) : P e := by
    have ha : a = x := g.src_eq.symm.trans ((congrArg _ h).trans e.src_eq)
    have hb : b = y := g.tgt_eq.symm.trans ((congrArg _ h).trans e.tgt_eq)
    subst a b
    have : g = e := by ext; exact h
    exact this ▸ hg
  exact transfer _ he (step R.p R.hp d hm)
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open CategoryTheory.MorphismProperty
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : D ⟶ C} (hp : trivialKanFibrations p)
    {a b : D _⦋0⦌} {d : Edge a b}
include hp
theorem coverLimit {K : SSet.{u}} (q : simplicialLeftCone K ⟶ D) :
    IsLimitDiagram (q ≫ p) ↔ IsLimitDiagram q :=
  isLimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences_of_trivialKanFibrations hp) q

theorem liftConeCover {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone (d.map p) π) :
    ∃ L : EdgeLimitCone d π, L.map p ((coverLimit hp _).2 L.isLimit) = Q := by
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  have hi : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let sq : CommSq (edgeDiagram d π) i p Q.cone := ⟨by rw [edgeDiagram_postcomp]; exact Q.base_eq.symm⟩
  let : HasLiftingProperty i p := (trivialKanFibrations_eq_rlp_monomorphisms.le _ hp) i hi
  have hl : IsLimitDiagram sq.lift := (coverLimit hp _).1 (by rw [sq.fac_right]; exact Q.isLimit)
  refine ⟨⟨sq.lift,sq.fac_left,hl⟩,?_⟩
  have extCone (A B : EdgeLimitCone (d.map p) π) (h : A.cone = B.cone) : A = B := by
    cases A; cases B; congr
  exact extCone _ _ sq.fac_right

theorem liftBundleCover (B : ArrowConeBundle (d.map p)) :
    ∃ L : ArrowConeBundle d, L.map p (fun q h => (coverLimit hp q).2 h) = B := by
  let chooseCone {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone (d.map p) π) := (liftConeCover hp Q).choose
  refine ⟨⟨fun n => chooseCone (B.dom n),fun n => chooseCone (B.pull n),
    fun n => chooseCone (B.hemiSrc n),fun n => chooseCone (B.hemiTgt n),
    fun n => chooseCone (B.fibArrow n),fun n => chooseCone (B.fibJoin n)⟩,?_⟩
  cases B
  unfold ArrowConeBundle.map
  congr 1 <;> funext n <;> exact (liftConeCover hp _).choose_spec
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
theorem coverSquare {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) [F.Full] [F.Faithful] {a b : A} {a' b' : B}
    (ha : F.obj a = a') (hb : F.obj b = b') (g : a' ⟶ b') :
    ∃ f : a ⟶ b, ∀ {c : A} {c' : B} (hc : F.obj c = c')
      {l : b ⟶ c} {r : a ⟶ c} {l' : b' ⟶ c'} {r' : a' ⟶ c'},
      F.map l ≫ eqToHom hc = eqToHom hb ≫ l' →
      F.map r ≫ eqToHom hc = eqToHom ha ≫ r' →
      (f ≫ l = r ↔ g ≫ l' = r') := by
  subst a' b'
  refine ⟨F.preimage g, ?_⟩
  intro c c' hc l r l' r' hl hr
  subst c'
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp] at hl hr
  rw [← F.map_injective.eq_iff, F.map_comp, F.map_preimage, hl, hr]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
def RawThirdLaw {C : SSet.{u+1}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) : Prop :=
  ∀ (B : ArrowConeBundle e) {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone e (arrowShapeProj (pc r)))
    (Q' : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (g : HomotopyCategory.mk (Q.eval (pv r) (arrowShapeProj_zero_app _ _)) ⟶
      HomotopyCategory.mk (Q'.eval (av r') (arrowShapeProj_zero_app _ _))),
    let L := fun k hk => pullLeg r Q B (n := m+1) k hk ≫ B.rawδ (m+1)
    let T := fun k hk => g ≫ relLeg B (m+1) Q' r' k hk
    T (i₁' ≫ j') h'.inl_app = L (i₁ ≫ j) h.inl_app →
    T (i₂' ≫ j') h'.inr_app = L (i₂ ≫ j) h.inr_app →
    T c' h'.comul_app = L c h.comul_app

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem coverThird {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    {p : D ⟶ C} (hp : trivialKanFibrations p)
    {a b : D _⦋0⦌} {d : Edge a b} (hd : RawThirdLaw d) : RawThirdLaw (d.map p) := by
  intro B₀ m W R W' R' _ _ r r' i₁ i₂ j c i₁' i₂' j' c' h h' Q₀ Q₀'
  obtain ⟨B,rfl⟩ := liftBundleCover hp B₀
  obtain ⟨Q,rfl⟩ := liftConeCover hp Q₀
  obtain ⟨Q',rfl⟩ := liftConeCover hp Q₀'
  intro g L T h₁ h₂
  have he := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences_of_trivialKanFibrations
      ((isRightFibration_of_trivialKanFibrations hp).trivialKanFibrations_pointSliceMap a))
  let M := mapHomotopyCategory (pointSliceMap p a)
  let : M.IsEquivalence := he.isEquivalence_mapHomotopyCategory
  have hQ := (coverLimit hp _).2 Q.isLimit
  have hQ' := (coverLimit hp _).2 Q'.isLimit
  obtain ⟨f,H⟩ := coverSquare M
    (a := HomotopyCategory.mk (Q.eval (pv r) (arrowShapeProj_zero_app _ _)))
    (b := HomotopyCategory.mk (Q'.eval (av r') (arrowShapeProj_zero_app _ _)))
    (congrArg HomotopyCategory.mk (Q.eval_map p hQ (pv r) (arrowShapeProj_zero_app _ _)))
    (congrArg HomotopyCategory.mk (Q'.eval_map p hQ' (av r') (arrowShapeProj_zero_app _ _))) g
  have hF : ∀ {K : SSet.{u+1}} [K.Finite] (q : simplicialLeftCone K ⟶ D),
      IsLimitDiagram q → IsLimitDiagram (q ≫ p) := fun q => (coverLimit hp q).2
  have eqn := fun (k : Equator (m+2) ⟶ R) hk (k' : Equator (m+1) ⟶ R') hk' =>
    H (c := HomotopyCategory.mk (B.fibJoinVertex (m+1)))
      (congrArg HomotopyCategory.mk ((B.fibJoin (m+1)).eval_map p
        ((coverLimit hp _).2 (B.fibJoin (m+1)).isLimit) (fibJoinBase (m+1)) (fibJoinBase_proj _)))
      (mapRelLeg B p hF r' Q' hQ' k' hk') (mapPullBoundary B p hF r Q hQ k hk)
  exact (eqn c h.comul_app c' h'.comul_app).1
    (hd B h h' Q Q' f ((eqn (i₁ ≫ j) h.inl_app (i₁' ≫ j') h'.inl_app).2 h₁)
      ((eqn (i₂ ≫ j) h.inr_app (i₂' ≫ j') h'.inr_app).2 h₂))
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
theorem adjointTest {C : SSet.{u+1}} [C.Quasicategory] (hC : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (e : Edge x y) [Mono (SSet.yonedaEquiv.symm e.edge)] (a : C _⦋0⦌) :
    ∃ (L : spaces.{u} ⟶ C) (F : C ⟶ spaces.{u}), IsQuasicategoryLeftAdjoint L F ∧
      Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) pointSpace) ≅ HomotopyCategory.mk a) ∧
      ComponentThird (e.map F) := by
  obtain ⟨p⟩ := hC.nonempty_geometricMorphism_to_spaces
  obtain ⟨c,hc⟩ := exists_isTensoringCone_geometricMorphism p
  obtain ⟨G,hG⟩ := hC.exists_isCorepresentedInSmallSpaces a
  obtain ⟨H,hH,h₀,ht,-⟩ := extendTest e G
  have ha := isQuasicategoryLeftAdjoint_tensorLeft p hc hG
  have hh := HigherToposTheory.areHomotopic_of_isEquivalenceCylinder H hH
  rw [h₀] at hh
  exact ⟨_,_,ha.of_areHomotopic_right hh,hc.nonempty_iso_tensorLeft_point p a,ht⟩
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
def AdjointDetection : Prop :=
  ∀ {C : SSet.{u+1}} [C.Quasicategory] {x : C _⦋0⦌}
    (A B : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ C)) _⦋0⦌)
    (L : spaces.{u} ⟶ C) (F : C ⟶ spaces.{u}), IsQuasicategoryLeftAdjoint L F →
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) pointSpace) ≅ HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ C)).app (op ⦋0⦌) A)) →
    ∀ l r : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B,
    let M := mapHomotopyCategory (pointSliceMap F x)
    (∀ (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (F.app (op ⦋0⦌) x))
      (z : π₀ (pointSliceFiber ((pointSliceMap F x).app (op ⦋0⦌) A) s)),
      actFiber s (M.map l) z = actFiber s (M.map r) z) → l = r

set_option backward.isDefEq.respectTransparency false in
theorem detectThird (detect : AdjointDetection.{u})
    {C : SSet.{u+1}} [C.Quasicategory] (hC : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (e : Edge x y) : RawThirdLaw e := by
  refine edgeCover (fun f => RawThirdLaw f) ?_ e
  intro D _ p hp a b d hm
  apply coverThird hp
  have hD : IsInfinityTopos.{u,u+1} D := hC.of_categoricalEquivalences_target
    (categoricalEquivalences_of_trivialKanFibrations hp)
  intro B m W R W' R' _ _ r r' i₁ i₂ j c i₁' i₂' j' c' h h' Q Q' g L T h₁ h₂
  let A := Q.eval (pv r) (arrowShapeProj_zero_app _ _)
  obtain ⟨U,F,hUF,hi,ht⟩ := adjointTest hD d
    ((simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{u+1}) ⟶ D)).app (op ⦋0⦌) A)
  refine detect A _ U F hUF hi _ _ ?_
  intro s z
  exact testThird F (fun q hq => hUF.isLimitDiagram_comp q hq) ht B h h' Q Q'
    (hUF.isLimitDiagram_comp _ Q.isLimit) (hUF.isLimitDiagram_comp _ Q'.isLimit) g s z h₁ h₂
end
end HigherToposTheory.RelativeHomotopySequence
end
