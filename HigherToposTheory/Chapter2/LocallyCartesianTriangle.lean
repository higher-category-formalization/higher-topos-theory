module

public import HigherToposTheory.Chapter5.AssociatedIntervalComposition
public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.AssociatedIntervalComposition
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter3.MarkedTriangleRestrictions
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Transition functors of a locally Cartesian triangle

HTT Remark 2.4.2.9 (April 9, 2017, printed pp. 124–125,
[PDF pp. 142–143](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=142)).
The two successive Cartesian families extend over the original base triangle
by inner lifting. In the pullback over its long edge, factor the resulting
long family through the chosen Cartesian family. The first face of this
factorization is the comparison in the original source fiber.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X S : SSet.{u}} {p : X ⟶ S}

local notation "I" => Δ[1]
local notation "D₂" => Δ[2]
local notation "P" => Δ[0]

/-- Every edge of the original base has a transition functor on its strict fibers.
Its associated functors form one homotopy class. -/
theorem exists_isAssociatedRight_of_locallyCartesian (hp : IsLocallyCartesianFibration p) (e : I ⟶ S) :
    ∃ g, (ofEdge p e).IsAssociatedRight g ∧
      ∀ g', (ofEdge p e).IsAssociatedRight g' ↔ AreHomotopic g' g := by
  let M := ofEdge p e
  have : IsIso M.source := by
    change IsIso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv
    infer_instance
  let : InnerFibration p := hp.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : P ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight_of_isIso_source (hp.2 e)
  exact ⟨g, hg, fun g' ↦ M.isAssociatedRight_iff_areHomotopic (hp.2 e) (g' := g') hg⟩

/-- The strict fiber over a vertex of the original base triangle. -/
abbrev TriangleFiber (p : X ⟶ S) (σ : D₂ ⟶ S) (i : Fin 3) : SSet.{u} :=
  pullback p (triangleVertex σ i)

/-- The interval correspondence of a face, with the original strict fibers as endpoints. -/
abbrev strictTriangleEdge (p : X ⟶ S) (σ : D₂ ⟶ S) (i : Fin 3) :=
  triangleEdge p σ (TriangleFiber p σ) (fun _ ↦ 𝟙 _) (fun _ ↦ id_mem categoricalEquivalences _) i

/-- A choice of transport functor and its Cartesian family over an actual edge of the triangle. -/
structure TriangleEdgeTransport (p : X ⟶ S) (σ : D₂ ⟶ S) (i : Fin 3) where
  /-- The contravariant transition functor on the strict endpoint fibers. -/
  map : TriangleFiber p σ (i.succAbove 1) ⟶ TriangleFiber p σ (i.succAbove 0)
  /-- The Cartesian cylinder in the pullback over this edge. -/
  cylinder : (strictTriangleEdge p σ i).Cylinder
    (map ≫ (strictTriangleEdge p σ i).sourceInclusion) (strictTriangleEdge p σ i).targetInclusion
  /-- The vertical paths in the cylinder are Cartesian lifts. -/
  cartesian (y : TriangleFiber p σ (i.succAbove 1) _⦋0⦌) :
    IsCartesianEdge (strictTriangleEdge p σ i).projection (intervalEdge y ≫ cylinder.hom)

namespace TriangleEdgeTransport

variable {σ : D₂ ⟶ S} {i : Fin 3} (F : TriangleEdgeTransport p σ i)

/-- The chosen family viewed in the original total space. -/
abbrev family : TriangleFiber p σ (i.succAbove 1) ⊗ I ⟶ X :=
  F.cylinder.hom ≫ pullback.fst p (stdSimplex.δ i ≫ σ)

theorem over : F.family ≫ p = snd _ _ ≫ stdSimplex.δ i ≫ σ := by
  have hw : F.cylinder.hom ≫ pullback.snd p (stdSimplex.δ i ≫ σ) = snd _ _ :=
    F.cylinder.over
  rw [family, Category.assoc, pullback.condition, ← Category.assoc, hw]

theorem source : intervalFace _ 0 ≫ F.family = F.map ≫ pullback.fst _ _ := by
  rw [family, ← Category.assoc, F.cylinder.atSource, Category.assoc]
  congr 1
  exact (triangleEdge_source_fst p σ _ _ _ i).trans (Category.id_comp _)

theorem target : intervalFace _ 1 ≫ F.family = pullback.fst _ _ := by
  rw [family, ← Category.assoc, F.cylinder.atTarget]
  exact (triangleEdge_target_fst p σ _ _ _ i).trans (Category.id_comp _)

theorem locallyCartesian (y : TriangleFiber p σ (i.succAbove 1) _⦋0⦌) :
    IsLocallyCartesianEdge p (intervalEdge y ≫ F.family) := by
  rw [family, ← Category.assoc, ← isLocallyCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback p (stdSimplex.δ i ≫ σ))]
  exact (F.cartesian y).isLocallyCartesianEdge

theorem isAssociatedRight : (strictTriangleEdge p σ i).IsAssociatedRight F.map :=
  ⟨F.cylinder, F.cartesian⟩

theorem nonempty (hp : IsLocallyCartesianFibration p) (σ : D₂ ⟶ S) (i : Fin 3) :
    Nonempty (TriangleEdgeTransport p σ i) := by
  let M := strictTriangleEdge p σ i
  have : IsIso M.source := by
    change IsIso (𝟙 _ ≫ (triangleEdgeFiberIso p σ i 0).inv)
    infer_instance
  obtain ⟨f, G, hG⟩ := M.exists_isAssociatedRight_of_isIso_source (hp.2 _)
  exact ⟨⟨f, G, hG⟩⟩

/-- The choice of a transition functor on the actual fibers is well-defined up to homotopy. -/
theorem areHomotopic (hp : IsLocallyCartesianFibration p) (G : TriangleEdgeTransport p σ i) :
    AreHomotopic F.map G.map := by
  let : InnerFibration p := hp.innerFibration
  let : (TriangleFiber p σ (i.succAbove 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  exact (strictTriangleEdge p σ i).areHomotopic_of_isAssociatedRight (hp.2 _)
    F.isAssociatedRight G.isAssociatedRight

end TriangleEdgeTransport

private theorem intervalFace_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (j : Fin 2) :
    intervalFace K j ≫ (f ▷ I) = f ≫ intervalFace L j := by
  rw [intervalFace, intervalFace, lift_whiskerRight, comp_lift,
    Category.id_comp, Category.comp_id, SSet.comp_const]

private theorem intervalFace_coface (K : SSet.{u}) (i : Fin 3) (j : Fin 2) :
    intervalFace K j ≫ (K ◁ stdSimplex.δ i) =
      lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove j))) := by
  rw [intervalFace, lift_whiskerLeft]
  congr 1

private abbrev atVertex {K : SSet.{u}} (y : K _⦋0⦌) (L : SSet.{u}) : L ⟶ K ⊗ L :=
  lift (SSet.const y) (𝟙 L)

private theorem atVertex_whisker {K L M : SSet.{u}} (y : K _⦋0⦌) (a : L ⟶ M) :
    atVertex y L ≫ (K ◁ a) = a ≫ atVertex y M := by
  simp only [atVertex, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.comp_id,
    Category.id_comp]

variable {σ : D₂ ⟶ S}

local notation "V" => TriangleFiber p σ

private abbrev shortFamily (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) :
    V 2 ⊗ I ⟶ X := (G.map ▷ I) ≫ F.family

private theorem shortFamily_join (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) :
    intervalFace (V 2) 1 ≫ shortFamily F G = intervalFace (V 2) 0 ≫ G.family := by
  rw [shortFamily, ← Category.assoc, intervalFace_whiskerRight, Category.assoc]
  have hF : intervalFace (V 1) 1 ≫ F.family = pullback.fst p (triangleVertex σ 1) := F.target
  change G.map ≫ intervalFace (V 1) 1 ≫ F.family = _
  rw [hF]
  exact G.source.symm

/-- A parametrized lift of the original base triangle extending the chosen short transports. -/
structure ShortTransportTriangle (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) where
  /-- The family of triangles indexed by the final strict fiber. -/
  hom : V 2 ⊗ D₂ ⟶ X
  /-- The base simplex is the given simplex, including when it is degenerate. -/
  over : hom ≫ p = snd _ _ ≫ σ
  /-- The first face is the first chosen family pulled back along the second transition. -/
  first : (V 2 ◁ stdSimplex.δ 2) ≫ hom = (G.map ▷ I) ≫ F.family
  /-- The last face is the second chosen family. -/
  last : (V 2 ◁ stdSimplex.δ 0) ≫ hom = G.family

namespace ShortTransportTriangle

variable {F : TriangleEdgeTransport p σ 2} {G : TriangleEdgeTransport p σ 0}
  (T : ShortTransportTriangle F G)

/-- The long family obtained from the actual short-edge lifts. -/
abbrev long : V 2 ⊗ I ⟶ X := (V 2 ◁ stdSimplex.δ 1) ≫ T.hom

theorem long_over : T.long ≫ p = snd _ _ ≫ stdSimplex.δ 1 ≫ σ := by
  rw [long, Category.assoc, T.over, whiskerLeft_snd_assoc]

theorem long_source : intervalFace _ 0 ≫ T.long =
    (G.map ≫ F.map) ≫ pullback.fst _ _ := by
  have h : intervalFace (V 2) 0 ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace (V 2) 0 ≫ (V 2 ◁ stdSimplex.δ (2 : Fin 3)) := by
    rw [intervalFace_coface, intervalFace_coface]
    rfl
  have hF : intervalFace (V 1) 0 ≫ F.family = F.map ≫ pullback.fst p (triangleVertex σ 0) := F.source
  rw [long, ← Category.assoc, h, Category.assoc, T.first, ← Category.assoc,
    intervalFace_whiskerRight, Category.assoc]
  change G.map ≫ intervalFace (V 1) 0 ≫ F.family = _
  rw [hF, Category.assoc]
  rfl

theorem long_target : intervalFace _ 1 ≫ T.long = pullback.fst _ _ := by
  have h : intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (0 : Fin 3)) := by
    rw [intervalFace_coface, intervalFace_coface]
    rfl
  rw [long, ← Category.assoc, h,
    Category.assoc, T.last]
  exact G.target

end ShortTransportTriangle

private abbrev shortHorn (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) :
    V 2 ⊗ (horn 2 1 : SSet.{u}) ⟶ X :=
  innerHornGlue (shortFamily F G) G.family (shortFamily_join F G)

private theorem shortHorn_commSq (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) :
    CommSq (shortHorn F G) (V 2 ◁ (horn 2 1).ι) p (snd (V 2) D₂ ≫ σ) := by
  let H := shortHorn F G
  let i := V 2 ◁ (horn.{u} 2 1).ι
  let b := snd (V 2) D₂ ≫ σ
  change CommSq H i p b
  refine ⟨?_⟩
  apply (horn₂₁.isPushout.map (tensorLeft (V 2))).hom_ext
  · change (V 2 ◁ horn₂₁.ι₀₁) ≫ H ≫ p = (V 2 ◁ horn₂₁.ι₀₁) ≫ i ≫ b
    dsimp only [H, i, b, shortHorn]
    have hF : F.family ≫ p = snd (V 1) I ≫ stdSimplex.δ 2 ≫ σ := F.over
    rw [← Category.assoc, whiskerLeft_ι₀₁_innerHornGlue, shortFamily, Category.assoc, hF]
    change ((G.map : V 2 ⟶ V 1) ▷ I) ≫ snd (V 1) I ≫ stdSimplex.δ 2 ≫ σ = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, whiskerLeft_snd_assoc]
    exact whiskerRight_snd_assoc (G.map : V 2 ⟶ V 1) I _
  · change (V 2 ◁ horn₂₁.ι₁₂) ≫ H ≫ p = (V 2 ◁ horn₂₁.ι₁₂) ≫ i ≫ b
    dsimp only [H, i, b, shortHorn]
    rw [← Category.assoc, whiskerLeft_ι₁₂_innerHornGlue, G.over,
        ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, whiskerLeft_snd_assoc]
    rfl

private theorem exists_shortTriangle [InnerFibration p]
    (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0) :
    Nonempty (ShortTransportTriangle F G) := by
  let i := V 2 ◁ (horn.{u} 2 1).ι
  have hi : innerAnodyneExtensions i :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft (V 2)
  obtain ⟨T⟩ := ((hi _ (mem_innerFibrations p)).sq_hasLift (shortHorn_commSq F G)).exists_lift
  refine ⟨⟨T.l, T.fac_right, ?_, ?_⟩⟩
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, T.fac_left]
    exact whiskerLeft_ι₀₁_innerHornGlue ..
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, T.fac_left]
    exact whiskerLeft_ι₁₂_innerHornGlue ..

private theorem fst_intervalFace (K : SSet.{u}) (j : Fin 2) :
    fst K P ≫ intervalFace K j = K ◁ stdSimplex.δ j.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalFace, Category.assoc, lift_fst, Category.comp_id, whiskerLeft_fst]
  · rw [intervalFace, Category.assoc, lift_snd, SSet.comp_const, whiskerLeft_snd,
      stdSimplex_δ_rev, SSet.comp_const]

open MarkedSSet in
private theorem exists_factorFamily {M K : SSet.{u}} {q : M ⟶ I}
    (hq : IsCartesianFibration q) (L R : K ⊗ I ⟶ M)
    (hL : L ≫ q = snd _ _) (hR : R ≫ q = snd _ _)
    (hTarget : intervalFace K 1 ≫ L = intervalFace K 1 ≫ R)
    (hCart : ∀ y, IsCartesianEdge q (intervalEdge y ≫ R)) :
    ∃ U : K ⊗ D₂ ⟶ M, U ≫ q = snd _ _ ≫ stdSimplex.σ 0 ∧
      (K ◁ stdSimplex.δ 1) ≫ U = L ∧ (K ◁ stdSimplex.δ 0) ≫ U = R := by
  let B := stdSimplexFinalEdgeMarked.{u} 1
  let A := B.comap (horn 2 2).ι
  let po := horn₂₂.isPushout.{u}.map (tensorLeft K)
  have hj : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ L =
      (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ R := by
    rw [← show fst K P ≫ intervalFace K 1 = K ◁ stdSimplex.δ 0 from fst_intervalFace K 1,
      Category.assoc, Category.assoc, hTarget]
  let D : K ⊗ A.obj ⟶ M := po.desc L R hj
  have dL : (K ◁ horn₂₂.ι₀₂) ≫ D = L := po.inl_desc _ _ _
  have dR : (K ◁ horn₂₂.ι₁₂) ≫ D = R := po.inr_desc _ _ _
  let top : flat.obj K ⊗ A ⟶ natural q hq := ⟨D, fun {e} he ↦ by
    obtain ⟨⟨y, hy⟩, he⟩ := (mem_tensorObj_marked_iff _ _ _).1 he
    let r := e ≫ snd K A.obj
    have heq : e = lift (SSet.const y) r :=
      CartesianMonoidalCategory.hom_ext _ _ (hy.symm.trans (lift_fst _ _).symm)
        (lift_snd _ _).symm
    change r ≫ (horn 2 2).ι ∈ B.marked at he
    apply (mem_natural_marked_iff hq _).2
    rcases he with hex | ⟨v, hv⟩
    · have hr : r = horn₂₂.ι₁₂ := by
        apply (cancel_mono (horn 2 2).ι).1
        rw [horn.ι_ι]
        exact hex.trans (show finalEdge.{u} 1 = stdSimplex.δ 0 from by decide)
      rw [heq, hr, ← show intervalEdge y ≫ (K ◁ horn₂₂.ι₁₂) =
          lift (SSet.const y) horn₂₂.ι₁₂ from by
            rw [intervalEdge, lift_whiskerLeft, Category.id_comp],
        Category.assoc, dR]
      exact hCart y
    · have hr : r = SSet.const (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ r)) :=
        eq_const_of_comp_eq_const (horn 2 2).ι hv.symm
      let w : (K ⊗ A.obj) _⦋0⦌ := (y, yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ r))
      have hc : lift (SSet.const y : I ⟶ K)
          (SSet.const (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ r))) = SSet.const w := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, SSet.const_comp]
          rfl
        · rw [lift_snd, SSet.const_comp]
          rfl
      rw [heq, hr, hc, SSet.const_comp]
      exact hq.isCartesianEdge_const _⟩
  let bot : flat.obj K ⊗ B ⟶ sharp.obj I :=
    (sharpHomEquiv _ _).symm (snd K D₂ ≫ stdSimplex.σ 0)
  let j := flat.obj K ◁ lastHornInclusion.{u} 1
  have hδ (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      stdSimplex.δ.{u} i ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
    rcases hi with rfl | rfl
    · exact stdSimplex_δ_zero_comp_σ_zero
    · exact stdSimplex_δ_one_comp_σ_zero
  have sq : CommSq top j (naturalHom q hq) bot := ⟨by
    apply MarkedSSet.hom_ext
    change D ≫ q = j.hom ≫ snd K D₂ ≫ stdSimplex.σ 0
    rw [show j.hom = K ◁ (horn 2 2).ι from whiskerLeft_hom ..]
    apply po.hom_ext
    · change (K ◁ horn₂₂.ι₀₂) ≫ D ≫ q =
        (K ◁ horn₂₂.ι₀₂) ≫ (K ◁ (horn 2 2).ι) ≫ snd K D₂ ≫ stdSimplex.σ 0
      rw [← Category.assoc, dL, hL, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
        whiskerLeft_snd_assoc, hδ 1 (.inr rfl), Category.comp_id]
    · change (K ◁ horn₂₂.ι₁₂) ≫ D ≫ q =
        (K ◁ horn₂₂.ι₁₂) ≫ (K ◁ (horn 2 2).ι) ≫ snd K D₂ ≫ stdSimplex.σ 0
      rw [← Category.assoc, dR, hR, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
        whiskerLeft_snd_assoc, hδ 0 (.inl rfl), Category.comp_id]⟩
  obtain ⟨l⟩ := ((rlp_markedAnodyne_naturalHom hq) j
    (markedAnodyne_whiskerLeft (markedAnodyne_lastHornInclusion 1) _)).sq_hasLift sq |>.exists_lift
  have hl : (K ◁ (horn 2 2).ι) ≫ l.l.hom = D := by
    have h := congrArg Hom.hom l.fac_left
    rwa [comp_hom, whiskerLeft_hom] at h
  refine ⟨l.l.hom, congrArg Hom.hom l.fac_right, ?_, ?_⟩
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hl, dL]
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hl, dR]

variable {F : TriangleEdgeTransport p σ 2} {G : TriangleEdgeTransport p σ 0}

local notation "longEdge" => (stdSimplex.δ (1 : Fin 3) ≫ σ)

private abbrev liftLong (T : ShortTransportTriangle F G) : V 2 ⊗ I ⟶ pullback p longEdge :=
  pullback.lift T.long (snd _ _) T.long_over

/-- A comparison is obtained by factoring the long family of the short-edge triangle
through the chosen Cartesian family over the long edge. The first face gives a
natural transformation on the original strict fibers. -/
structure TransportComparison (T : ShortTransportTriangle F G) (H : TriangleEdgeTransport p σ 1) where
  /-- The factorization family in the pullback along the original long edge. -/
  hom : V 2 ⊗ D₂ ⟶ pullback p longEdge
  /-- The base of the factorization triangle is the source degeneracy of the interval. -/
  over : hom ≫ pullback.snd p longEdge = snd _ _ ≫ stdSimplex.σ 0
  /-- The long face is the composite family lifted to the long-edge pullback. -/
  long : (V 2 ◁ stdSimplex.δ 1) ≫ hom = pullback.lift T.long (snd _ _) T.long_over
  /-- The last face is the chosen long-edge transport cylinder. -/
  last : (V 2 ◁ stdSimplex.δ 0) ≫ hom = H.cylinder.hom

namespace TransportComparison

variable {T : ShortTransportTriangle F G} {H : TriangleEdgeTransport p σ 1}

private theorem nonempty_factor (hp : IsLocallyCartesianFibration p)
    (T : ShortTransportTriangle F G) (H : TriangleEdgeTransport p σ 1) :
    Nonempty (TransportComparison T H) := by
  have hTarget : intervalFace (V 2) 1 ≫ liftLong T = intervalFace (V 2) 1 ≫ H.cylinder.hom := by
    apply pullback.hom_ext
    · change (intervalFace (V 2) 1 ≫ liftLong T) ≫ pullback.fst p longEdge =
        (intervalFace (V 2) 1 ≫ H.cylinder.hom) ≫ pullback.fst p longEdge
      rw [Category.assoc, pullback.lift_fst, T.long_target, Category.assoc]
      exact H.target.symm
    · change (intervalFace (V 2) 1 ≫ liftLong T) ≫ pullback.snd p longEdge =
        (intervalFace (V 2) 1 ≫ H.cylinder.hom) ≫ pullback.snd p longEdge
      have hw : H.cylinder.hom ≫ pullback.snd p longEdge = snd (V 2) I := H.cylinder.over
      rw [Category.assoc, pullback.lift_snd, Category.assoc, hw]
  obtain ⟨U, hU, hL, hR⟩ := exists_factorFamily (hp.2 longEdge)
    (liftLong T) H.cylinder.hom (pullback.lift_snd _ _ _) H.cylinder.over hTarget H.cartesian
  exact ⟨⟨U, hU, hL, hR⟩⟩

/-- The short-edge lifts admit a comparison with any chosen long-edge transport. -/
theorem exists_transportComparison (hp : IsLocallyCartesianFibration p)
    (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
    (H : TriangleEdgeTransport p σ 1) :
    ∃ T : ShortTransportTriangle F G, Nonempty (TransportComparison T H) := by
  let : InnerFibration p := hp.innerFibration
  obtain ⟨T⟩ := exists_shortTriangle F G
  exact ⟨T, nonempty_factor hp T H⟩

variable (A : TransportComparison T H)

private abbrev firstFace : V 2 ⊗ I ⟶ X :=
  (V 2 ◁ stdSimplex.δ (2 : Fin 3)) ≫ A.hom ≫ pullback.fst p longEdge

private theorem source_longEdge :
    stdSimplex.δ (1 : Fin 2) ≫ longEdge = triangleVertex σ 0 := by
  rw [stdSimplex.δ_one_eq_const]
  exact triangleVertex_face σ 1 0

/-- The natural transformation from the composite of the short transitions
to the long transition, as a cylinder in the original strict source fiber. -/
def naturalTransformation : V 2 ⊗ I ⟶ V 0 :=
  pullback.lift A.firstFace (stdSimplex.isTerminalObj₀.from _) (by
    simp only [firstFace, Category.assoc, pullback.condition]
    rw [← Category.assoc A.hom, A.over, Category.assoc, whiskerLeft_snd_assoc,
      ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
      Category.assoc (stdSimplex.σ (0 : Fin 1)), source_longEdge]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ triangleVertex σ 0)
      (stdSimplex.isTerminalObj₀.hom_ext (snd (V 2) I ≫ stdSimplex.σ 0) _)))

/-- The cylinder starts at the actual composite of the short transitions. -/
theorem atSource : intervalFace (V 2) 0 ≫ A.naturalTransformation = G.map ≫ F.map := by
  apply pullback.hom_ext
  · have h : intervalFace (V 2) 0 ≫ (V 2 ◁ stdSimplex.δ (2 : Fin 3)) =
        intervalFace (V 2) 0 ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) := by
      rw [intervalFace_coface, intervalFace_coface]
      rfl
    rw [naturalTransformation, Category.assoc, pullback.lift_fst, firstFace,
      ← Category.assoc, h, Category.assoc, ← Category.assoc (V 2 ◁ _), A.long,
      Category.assoc, pullback.lift_fst]
    exact T.long_source
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The cylinder ends at the actual long transition. -/
theorem atTarget : intervalFace (V 2) 1 ≫ A.naturalTransformation = H.map := by
  apply pullback.hom_ext
  · have h : intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (2 : Fin 3)) =
        intervalFace (V 2) 0 ≫ (V 2 ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [intervalFace_coface, intervalFace_coface]
      rfl
    rw [naturalTransformation, Category.assoc, pullback.lift_fst, firstFace,
      ← Category.assoc, h, Category.assoc, ← Category.assoc (V 2 ◁ _), A.last]
    exact H.source
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The natural transformation as a simplex of the functor simplicial set. -/
def simplex : I ⟶ (ihom (V 2)).obj (V 0) :=
  curry A.naturalTransformation

/-- The source vertex in the functor simplicial set is the short-edge composite. -/
theorem simplex_atSource : stdSimplex.δ (1 : Fin 2) ≫ A.simplex =
    curry (fst (V 2) P ≫ G.map ≫ F.map) := by
  rw [simplex, ← curry_natural_left, ← show fst (V 2) P ≫ intervalFace (V 2) 0 =
    V 2 ◁ stdSimplex.δ 1 from fst_intervalFace (V 2) 0, Category.assoc, A.atSource]

/-- The target vertex in the functor simplicial set is the long-edge transition. -/
theorem simplex_atTarget : stdSimplex.δ (0 : Fin 2) ≫ A.simplex =
    curry (fst (V 2) P ≫ H.map) := by
  rw [simplex, ← curry_natural_left, ← show fst (V 2) P ≫ intervalFace (V 2) 1 =
    V 2 ◁ stdSimplex.δ 0 from fst_intervalFace (V 2) 1, Category.assoc, A.atTarget]

/-- The edge of the functor simplicial set represented by the comparison simplex. -/
def edge := Edge.mk' (yonedaEquiv A.simplex)

/-- Invertibility of the actual comparison edge in the homotopy category of the functor
quasicategory. -/
abbrev IsEquivalence : Prop := IsIso (HomotopyCategory.homMk A.edge)

private theorem map_edge_at (y : (V 2) _⦋0⦌) :
    yonedaEquiv.symm (A.edge.map
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (V 2) (V 0) y)).edge =
      intervalEdge y ≫ A.naturalTransformation := by
  rw [Edge.map_edge, edge, Edge.mk'_edge, ← yonedaEquiv_comp, Equiv.symm_apply_apply, simplex]
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation, ← Category.assoc,
    comp_lift, SSet.comp_const, Category.comp_id]
  have h := congrArg (intervalEdge y ≫ ·) (uncurry_curry A.naturalTransformation)
  simpa only [uncurry_eq, ← Category.assoc, intervalEdge, lift_whiskerLeft, Category.id_comp] using h

private theorem isCartesianFibration_toPoint {M : SSet.{u}} (q : M ⟶ P) [InnerFibration q] :
    IsCartesianFibration q := by
  refine ⟨inferInstance, fun e x _ ↦ ⟨stdSimplex.σ 0 ≫ x, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 _ from by decide,
      Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← Equiv.symm_apply_apply yonedaEquiv x, yonedaEquiv_symm_zero, SSet.comp_const]
    exact isPCartesianEdge_const q _

open LeanFormalizations.Quasicategories.PointwiseIsomorphisms in
/-- A comparison component is invertible in the strict source fiber exactly when
the corresponding long edge of the short-edge triangle is locally Cartesian. -/
theorem isIso_component_iff_locallyCartesian (hp : IsLocallyCartesianFibration p) (y : (V 2) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (A.edge.map (evaluation (V 2) (V 0) y))) ↔
      IsLocallyCartesianEdge p (intervalEdge y ≫ T.long) := by
  let : InnerFibration p := hp.innerFibration
  let : (V 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let e : I ⟶ S := longEdge
  let q := pullback.snd p e
  have hq : IsCartesianFibration q := hp.2 e
  rw [← isCartesianEdge_iff_isIso_homMk_of_isTerminal
    (pullback.snd p (triangleVertex σ 0)) stdSimplex.isTerminalObj₀, A.map_edge_at]
  let τ : D₂ ⟶ pullback p e := atVertex y D₂ ≫ A.hom
  have hface (i : Fin 3) : stdSimplex.δ i ≫ τ = intervalEdge y ≫ (V 2 ◁ stdSimplex.δ i) ≫ A.hom := by
    change stdSimplex.δ i ≫ atVertex y D₂ ≫ A.hom = atVertex y I ≫ (V 2 ◁ stdSimplex.δ i) ≫ A.hom
    rw [← Category.assoc, ← Category.assoc, atVertex_whisker]
  have hlast : IsCartesianEdge q (stdSimplex.δ 0 ≫ τ) := by
    rw [hface, A.last]
    exact H.cartesian y
  have h0 : (stdSimplex.δ 2 ≫ τ) ≫ pullback.fst p e =
      (intervalEdge y ≫ A.naturalTransformation) ≫ pullback.fst p (triangleVertex σ 0) := by
    rw [hface, Category.assoc, Category.assoc, Category.assoc, naturalTransformation,
      pullback.lift_fst]
  have h1 : (stdSimplex.δ 1 ≫ τ) ≫ pullback.fst p e = intervalEdge y ≫ T.long := by
    rw [hface, Category.assoc, A.long, pullback.lift_fst]
  have cart_iff {M B : SSet.{u}} {r : M ⟶ B} (hr : IsCartesianFibration r)
      (a : I ⟶ M) : IsCartesianEdge r a ↔ IsLocallyCartesianEdge r a :=
    ⟨IsCartesianEdge.isLocallyCartesianEdge, hr.isCartesianEdge_of_isLocallyCartesianEdge⟩
  rw [cart_iff (isCartesianFibration_toPoint (pullback.snd p (triangleVertex σ 0))),
    isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p (triangleVertex σ 0)),
    ← h0, ← h1, ← isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e),
    ← isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e)]
  exact (cart_iff hq _).symm.trans
    ((hq.isCartesianEdge_first_iff_long τ hlast).trans (cart_iff hq _))

/-- The comparison is invertible exactly when each long edge produced by
composing the chosen local lifts is locally Cartesian. -/
theorem isEquivalence_iff_locallyCartesian (hp : IsLocallyCartesianFibration p) :
    A.IsEquivalence ↔ ∀ y : (V 2) _⦋0⦌, IsLocallyCartesianEdge p (intervalEdge y ≫ T.long) := by
  let : InnerFibration p := hp.innerFibration
  let : (V 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  rw [IsEquivalence, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  exact forall_congr' (A.isIso_component_iff_locallyCartesian hp)

end TransportComparison

private theorem snd_atVertex {K L : SSet.{u}} (z : P ⟶ K) :
    snd P L ≫ atVertex (yonedaEquiv z) L = z ▷ L := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, whiskerRight_fst]
    calc
      _ = fst P L ≫ SSet.const (yonedaEquiv z) := (SSet.comp_const _ _).symm
      _ = _ := by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [Category.assoc, lift_snd, Category.comp_id, whiskerRight_snd]

private theorem vertex_intervalFace {K : SSet.{u}} (z : P ⟶ K) (j : Fin 2) :
    stdSimplex.δ j.rev ≫ intervalEdge (yonedaEquiv z) = z ≫ intervalFace K j := by
  rw [intervalEdge, intervalFace, comp_lift, comp_lift, SSet.comp_const, SSet.comp_const,
    Category.comp_id, stdSimplex_δ_rev]
  congr 1
  exact (yonedaEquiv_symm_zero (yonedaEquiv z)).symm.trans (Equiv.symm_apply_apply _ _)

set_option maxHeartbeats 800000 in
open AssociatedRelativeOvercategory in
private theorem exists_transport_at (hp : IsLocallyCartesianFibration p)
    (i : Fin 3) (z : P ⟶ V (i.succAbove 1)) (a : I ⟶ X)
    (ha : a ≫ p = stdSimplex.δ i ≫ σ)
    (hz : stdSimplex.δ 0 ≫ a = z ≫ pullback.fst _ _)
    (hc : IsLocallyCartesianEdge p a) :
    ∃ F : TriangleEdgeTransport p σ i, intervalEdge (yonedaEquiv z) ≫ F.family = a := by
  let e : I ⟶ S := stdSimplex.δ i ≫ σ
  let M := strictTriangleEdge p σ i
  let q := pullback.snd p e
  have hq : IsCartesianFibration q := hp.2 e
  let d : I ⟶ pullback p e := pullback.lift a (𝟙 _) (ha.trans (Category.id_comp _).symm)
  have hd : d ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hdCart : IsCartesianEdge q d := by
    apply isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id q d hd
    rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e)]
    rwa [pullback.lift_fst]
  let k : P ⊗ I ⟶ pullback p e := snd _ _ ≫ d
  have hkOver : k ≫ q = snd _ _ := by rw [Category.assoc, hd, Category.comp_id]
  have hkCart (y : P _⦋0⦌) : IsCartesianEdge q (intervalEdge y ≫ k) := by
    rw [show k = snd P I ≫ d from rfl, ← Category.assoc, lift_snd, Category.id_comp]
    exact hdCart
  let s := sectionsOfFamily hq k hkOver hkCart
  have hTargetFamily : intervalFace P 1 ≫ k = z ≫ M.targetInclusion := by
    apply pullback.hom_ext
    · have ht : M.targetInclusion ≫ pullback.fst p e =
          pullback.fst p (triangleVertex σ (i.succAbove 1)) :=
        (triangleEdge_target_fst p σ _ _ _ i).trans (Category.id_comp _)
      change (intervalFace P 1 ≫ snd P I ≫ d) ≫ pullback.fst p e =
        (z ≫ M.targetInclusion) ≫ pullback.fst p e
      simp only [Category.assoc, ht]
      rw [← hz, ← Category.assoc, lift_snd, ← stdSimplex.δ_zero_eq_const,
        show d ≫ pullback.fst p e = a from pullback.lift_fst _ _ _]
    · change (intervalFace P 1 ≫ k) ≫ q = (z ≫ M.target ≫ pullback.fst q _) ≫ q
      rw [Category.assoc, hkOver, lift_snd, Category.assoc, Category.assoc, pullback.condition]
      exact (SSet.comp_const _ _).symm
  have hTarget : s ≫ sectionEvaluation hq 1 = z ≫ M.target := by
    apply fiberHom_ext (q := q) (i := 1)
    exact (Category.assoc _ _ _).trans ((sectionEvaluation_fst hq 1 s).trans
      ((congrArg (intervalFace P 1 ≫ ·) (family_sectionsOfFamily hq k hkOver hkCart)).trans
        (hTargetFamily.trans (Category.assoc _ _ _).symm)))
  have hm : (monomorphisms SSet.{u}) z := stdSimplex.isTerminalObj₀.mono_from z
  let sq : CommSq s z (sectionEvaluation hq 1) M.target := ⟨hTarget⟩
  obtain ⟨l⟩ := ((sectionEvaluation_final_rlp hq) z hm).sq_hasLift sq |>.exists_lift
  let f := l.l ≫ sectionEvaluation hq 0 ≫ (triangleEdgeFiberIso p σ i 0).hom
  have hSrc : f ≫ M.source = l.l ≫ sectionEvaluation hq 0 := by
    change (l.l ≫ sectionEvaluation hq 0 ≫ (triangleEdgeFiberIso p σ i 0).hom) ≫
      (𝟙 _ ≫ (triangleEdgeFiberIso p σ i 0).inv) = _
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let F : TriangleEdgeTransport p σ i := ⟨f,
    ⟨sectionFamily hq l.l, sectionFamily_over hq l.l,
      by
        rw [← sectionEvaluation_fst, ← Category.assoc, ← hSrc, Category.assoc]
        rfl,
      by
        rw [← sectionEvaluation_fst, ← Category.assoc, l.fac_right]
        rfl⟩,
    sectionFamily_cartesian hq l.l⟩
  refine ⟨F, ?_⟩
  have hFamily : (z ▷ I) ≫ sectionFamily hq l.l = snd P I ≫ d := by
    rw [← family_precomp, l.fac_left, family_sectionsOfFamily]
  have hAt : intervalEdge (yonedaEquiv z) ≫ sectionFamily hq l.l = d := by
    let j : I ⟶ P ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 _)
    have hj : j ≫ snd P I = 𝟙 _ := lift_snd _ _
    have hj' : j ≫ (z ▷ I) = intervalEdge (yonedaEquiv z) := by
      rw [← snd_atVertex, ← Category.assoc, hj, Category.id_comp]
    calc
      _ = (j ≫ (z ▷ I)) ≫ sectionFamily hq l.l := congrArg (· ≫ _) hj'.symm
      _ = j ≫ snd P I ≫ d := by rw [Category.assoc, hFamily]
      _ = d := by rw [← Category.assoc, hj, Category.id_comp]
  change intervalEdge (yonedaEquiv z) ≫ sectionFamily hq l.l ≫ pullback.fst p e = a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst p e) hAt).trans (pullback.lift_fst _ _ _))

private theorem exists_shortTriangle_at [InnerFibration p]
    (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
    (z : P ⟶ V 2) (τ : D₂ ⟶ X) (hτ : τ ≫ p = σ)
    (hfirst : intervalEdge (yonedaEquiv z) ≫ shortFamily F G = stdSimplex.δ 2 ≫ τ)
    (hlast : intervalEdge (yonedaEquiv z) ≫ G.family = stdSimplex.δ 0 ≫ τ) :
    ∃ T : ShortTransportTriangle F G, atVertex (yonedaEquiv z) D₂ ≫ T.hom = τ := by
  let i := (horn.{u} 2 1).ι
  let H := shortHorn F G
  let b := snd (V 2) D₂ ≫ σ
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) z i
  have hinl : po.inl ≫ po.ι = V 2 ◁ i := po.inl_ι
  have hinr : po.inr ≫ po.ι = z ▷ D₂ := po.inr_ι
  have hi : innerAnodyneExtensions i :=
    innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)
  let : Mono z := stdSimplex.isTerminalObj₀.mono_from z
  have hpo : innerAnodyneExtensions po.ι :=
    (innerAnodyneExtensions.arrow_mk_iso_iff
      (Arrow.PushoutProduct.braiding (Arrow.mk i) (Arrow.mk z))).1
      (innerAnodyneExtensions_pushoutProduct hi z)
  have hGlue : (z ▷ (horn 2 1 : SSet.{u})) ≫ H = (P ◁ i) ≫ snd P D₂ ≫ τ := by
    apply (horn₂₁.isPushout.map (tensorLeft P)).hom_ext
    · change (P ◁ horn₂₁.ι₀₁) ≫ (z ▷ _) ≫ H =
        (P ◁ horn₂₁.ι₀₁) ≫ (P ◁ i) ≫ snd P D₂ ≫ τ
      rw [← Category.assoc, whisker_exchange, Category.assoc, show H = shortHorn F G from rfl,
        shortHorn, whiskerLeft_ι₀₁_innerHornGlue, ← snd_atVertex (L := I) z,
        Category.assoc, hfirst, ← MonoidalCategory.whiskerLeft_comp_assoc,
        show horn₂₁.ι₀₁ ≫ i = stdSimplex.δ (2 : Fin 3) from horn.ι_ι .., whiskerLeft_snd_assoc]
    · change (P ◁ horn₂₁.ι₁₂) ≫ (z ▷ _) ≫ H =
        (P ◁ horn₂₁.ι₁₂) ≫ (P ◁ i) ≫ snd P D₂ ≫ τ
      rw [← Category.assoc, whisker_exchange, Category.assoc, show H = shortHorn F G from rfl,
        shortHorn, whiskerLeft_ι₁₂_innerHornGlue, ← snd_atVertex (L := I) z,
        Category.assoc, hlast, ← MonoidalCategory.whiskerLeft_comp_assoc,
        show horn₂₁.ι₁₂ ≫ i = stdSimplex.δ (0 : Fin 3) from horn.ι_ι .., whiskerLeft_snd_assoc]
  let top := po.isPushout.desc H (snd P D₂ ≫ τ) hGlue
  have ht₁ : po.inl ≫ top = H := po.isPushout.inl_desc _ _ _
  have ht₂ : po.inr ≫ top = snd P D₂ ≫ τ := po.isPushout.inr_desc _ _ _
  have sq : CommSq top po.ι p b := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, ht₁, ← Category.assoc, hinl]
      exact (shortHorn_commSq F G).w
    · rw [← Category.assoc, ht₂, Category.assoc, hτ, ← Category.assoc, hinr]
      exact (whiskerRight_snd_assoc z D₂ σ).symm⟩
  obtain ⟨l⟩ := ((hpo _ (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hl : (V 2 ◁ i) ≫ l.l = H := by rw [← hinl, Category.assoc, l.fac_left, ht₁]
  let T : ShortTransportTriangle F G := ⟨l.l, l.fac_right, by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), MonoidalCategory.whiskerLeft_comp, Category.assoc, hl]
    exact whiskerLeft_ι₀₁_innerHornGlue .., by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), MonoidalCategory.whiskerLeft_comp, Category.assoc, hl]
    exact whiskerLeft_ι₁₂_innerHornGlue ..⟩
  refine ⟨T, ?_⟩
  have hr : (z ▷ D₂) ≫ T.hom = snd P D₂ ≫ τ := by
    change (z ▷ D₂) ≫ l.l = _
    rw [← hinr, Category.assoc, l.fac_left, ht₂]
  let j : D₂ ⟶ P ⊗ D₂ := lift (stdSimplex.isTerminalObj₀.from D₂) (𝟙 _)
  have hj : j ≫ snd P D₂ = 𝟙 _ := lift_snd _ _
  let : Epi (snd P D₂) := epi_of_epi_fac hj
  rwa [← snd_atVertex, Category.assoc, cancel_epi] at hr

private theorem exists_shortTriangle_of_local_lifts (hp : IsLocallyCartesianFibration p)
    (τ : D₂ ⟶ X) (hτ : τ ≫ p = σ)
    (h₂ : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ τ))
    (h₀ : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ τ)) :
    ∃ (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
      (T : ShortTransportTriangle F G) (y : (V 2) _⦋0⦌),
      intervalEdge y ≫ T.long = stdSimplex.δ 1 ≫ τ := by
  let : InnerFibration p := hp.innerFibration
  let x : P ⟶ V 2 := pullback.lift (stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ τ) (𝟙 P) (by
    rw [Category.id_comp, Category.assoc, Category.assoc, hτ, stdSimplex.δ_zero_eq_const]
    exact triangleVertex_face σ 0 1)
  have hlastOver : (stdSimplex.δ 0 ≫ τ) ≫ p = stdSimplex.δ 0 ≫ σ := by
    rw [Category.assoc, hτ]
  obtain ⟨G, hG⟩ := exists_transport_at hp 0 x (stdSimplex.δ 0 ≫ τ) hlastOver
    (pullback.lift_fst _ _ _).symm h₀
  have hx : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ τ =
      (x ≫ G.map) ≫ pullback.fst p (triangleVertex σ 1) := by
    have hG0 : intervalFace (V 2) 0 ≫ G.family = G.map ≫ pullback.fst p (triangleVertex σ 1) :=
      G.source
    calc
      _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ 0 ≫ τ := by
        rw [← Category.assoc, ← Category.assoc, show
          stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from by decide]
      _ = _ := by
        rw [← hG, ← Category.assoc]
        change (stdSimplex.δ (1 : Fin 2) ≫
          (intervalEdge (yonedaEquiv x) : I ⟶ V 2 ⊗ I)) ≫ G.family = _
        rw [show stdSimplex.δ (1 : Fin 2) ≫ intervalEdge (yonedaEquiv x) =
          x ≫ intervalFace (V 2) 0 from vertex_intervalFace x 0,
          Category.assoc, hG0, Category.assoc]
  have hfirstOver : (stdSimplex.δ 2 ≫ τ) ≫ p = stdSimplex.δ 2 ≫ σ := by
    rw [Category.assoc, hτ]
  obtain ⟨F, hF⟩ := exists_transport_at hp 2 (x ≫ G.map) (stdSimplex.δ 2 ≫ τ) hfirstOver hx h₂
  have hfirst : intervalEdge (yonedaEquiv x) ≫ shortFamily F G = stdSimplex.δ 2 ≫ τ := by
    rw [shortFamily, ← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp,
      ← SSet.yonedaEquiv_comp]
    exact hF
  obtain ⟨T, hT⟩ := exists_shortTriangle_at F G x τ hτ hfirst hG
  refine ⟨F, G, T, yonedaEquiv x, ?_⟩
  rw [ShortTransportTriangle.long, ← Category.assoc,
    show intervalEdge (yonedaEquiv x) ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) =
      stdSimplex.δ 1 ≫ atVertex (yonedaEquiv x) D₂ from atVertex_whisker ..,
    Category.assoc, hT]

/-- **HTT Remark 2.4.2.9.** A locally Cartesian fibration is Cartesian exactly
when every comparison of transports on the strict fibers of an original base
triangle is an equivalence of functors. -/
theorem isCartesianFibration_iff_transportComparisons (hp : IsLocallyCartesianFibration p) :
    IsCartesianFibration p ↔ ∀ (σ : D₂ ⟶ S)
      (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
      (H : TriangleEdgeTransport p σ 1) (T : ShortTransportTriangle F G)
      (A : TransportComparison T H), A.IsEquivalence := by
  constructor
  · intro hc σ F G H T A
    apply (A.isEquivalence_iff_locallyCartesian hp).2
    intro y
    let τ : D₂ ⟶ X := atVertex y D₂ ≫ T.hom
    have hface (i : Fin 3) :
        stdSimplex.δ i ≫ τ =
          intervalEdge y ≫ (TriangleFiber p σ 2 ◁ stdSimplex.δ i) ≫ T.hom := by
      change stdSimplex.δ i ≫ atVertex y D₂ ≫ T.hom =
        atVertex y I ≫ (TriangleFiber p σ 2 ◁ stdSimplex.δ i) ≫ T.hom
      rw [← Category.assoc, ← Category.assoc, atVertex_whisker]
    have h₂ : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ τ) := by
      rw [hface, T.first, ← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
      exact F.locallyCartesian (G.map.app _ y)
    have h₀ : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ τ) := by
      rw [hface, T.last]
      exact G.locallyCartesian y
    rw [ShortTransportTriangle.long, ← hface]
    exact hc.isLocallyCartesianEdge_long τ h₂ h₀
  · intro h
    apply (hp.isCartesianFibration_tfae.out 1 2).2
    intro τ h₂ h₀
    obtain ⟨F, G, T, y, hy⟩ := exists_shortTriangle_of_local_lifts hp τ rfl h₂ h₀
    obtain ⟨H⟩ := TriangleEdgeTransport.nonempty hp (τ ≫ p) 1
    obtain ⟨A⟩ := TransportComparison.nonempty_factor hp T H
    rw [← hy]
    exact (A.isEquivalence_iff_locallyCartesian hp).1 (h _ F G H T A) y

end

end HigherToposTheory.IntervalCorrespondence
