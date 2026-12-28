module

public import HigherToposTheory.Chapter2.CartesianRightMappingSquare
public import HigherToposTheory.Chapter2.LeftMappingSpaces
public import HigherToposTheory.Chapter5.RepresentableSliceComparison
public import HigherToposTheory.Chapter6.LeftFibrationUniqueness

import HigherToposTheory.Chapter1.HigherHornTrivialKan
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.FixedSourceArrows
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.MappingSpaceTransport
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Left-fibration transport along Cartesian cylinders and initial fibers

Reusable left-fibration comparison lemmas for `SliceShapeRepresentability`:

1. `leftFibrationCovariantZigzag_pullback_of_areHomotopic`: pulling back a left fibration along
   homotopic maps yields covariantly equivalent left fibrations.
2. `leftFibrationCovariantZigzag_pointUnder_of_iso`: isomorphic vertices of a quasicategory have
   covariantly equivalent point undercategories.
3. `fixedSource_zigzag_pointUnder_public`: covariant equivalence between `fixedSourceArrowsTarget x`
   and `simplicialUndercategoryProjection (SSet.const x)`.
4. `leftFibrationCovariantZigzag_fixedSource_of_cartesianCylinder`: for a Cartesian fibration
   `π : E ⟶ B`, a vertex `t₀ ∈ E` lying over an initial vertex `π(t₀)` of `B`, and a cylinder
   `R : Δ¹ ⊗ S ⟶ E` whose fibers over every vertex of `S` are `π`-Cartesian edges, the pullbacks
   of `fixedSourceArrowsTarget t₀` along the `0`- and `1`-endpoints of `R` are covariantly
   equivalent over `S`.
5. `leftFibrationCovariantZigzag_fiber_undercategory_of_isInitial`: when `b₀` is initial in `B`,
   the fiber inclusion `E_{b₀} ↪ E` induces a covariant equivalence on point undercategories of
   any vertex `t₀ ∈ E_{b₀}`.
6. `exists_isInitial_of_leftFibrationCovariantZigzag`: a `LeftFibrationCovariantZigzag` between
   left fibrations preserves initial vertices over a prescribed base vertex.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

local instance : leftAnodyneExtensions.{v}.RespectsIso := by
  unfold leftAnodyneExtensions; infer_instance

local instance : leftAnodyneExtensions.{v}.IsMultiplicative := by
  unfold leftAnodyneExtensions; infer_instance

local instance : rightAnodyneExtensions.{v}.RespectsIso := by
  unfold rightAnodyneExtensions; infer_instance

private theorem yonedaEquiv_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (f : Δ[m.len] ⟶ X) :
    X.map φ.op (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.map φ ≫ f) := by
  have hNat := NatTrans.naturality_apply f φ.op (stdSimplex.objEquiv.symm (𝟙 m))
  rw [SSet.yonedaEquiv_comp]
  exact hNat.symm.trans (congrArg (f.app (op n)) (by apply stdSimplex.objEquiv.injective; ext i; rfl))

private theorem yonedaEquiv_symm_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (σ : X.obj (op m)) :
    stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (X.map φ.op σ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_map_local, Equiv.apply_symm_apply]

private theorem hasSimplicialHomotopyInverse_of_isIso_local {A B : SSet.{v}} [A.KanComplex]
    [B.KanComplex] (f : A ⟶ B) [IsIso f] : HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1
    (SSet.categoricalEquivalences.of_isIso f)

private theorem hasSimplicialHomotopyInverse_comp_local {A B C : SSet.{v}} [A.KanComplex]
    [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg))

private theorem hasSimplicialHomotopyInverse_of_comp_right_local {A B C : SSet.{v}} [A.KanComplex]
    [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_postcomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hfg))

private theorem kanComplex_terminal_local : (⊤_ SSet.{v}).KanComplex := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  change HomotopicalAlgebra.Fibration (terminal.from (⊤_ SSet.{v}))
  let e : (Δ[0] : SSet.{v}) ≅ ⊤_ SSet.{v} := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (⊤_ SSet.{v}) = e.inv ≫ terminal.from (Δ[0] : SSet.{v}) from
    terminalIsTerminal.hom_ext _ _]
  infer_instance

private theorem homMk_surjective_local {X : SSet.{v}} [X.Quasicategory]
    {x y : X _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

private theorem isIso_lift_id_point_local (X : SSet.{v}) :
    IsIso (lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)) :=
  ⟨⟨fst X (Δ[0] : SSet.{v}), lift_fst _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

private theorem isIso_lift_point_id_local (X : SSet.{v}) :
    IsIso (lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X)) :=
  ⟨⟨snd (Δ[0] : SSet.{v}) X, lift_snd _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp⟩⟩

private theorem rightAnodyneExtensions_of_isPullback_smoothMaps {A B X Y : SSet.{v}}
    {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (hPb : IsPullback t l r b) (hr : smoothMaps r) (hb : rightAnodyneExtensions b) :
    rightAnodyneExtensions t := by
  let f : Over.mk b ⟶ Over.mk (𝟙 Y) := Over.homMk b (Category.comp_id b)
  have hPbRA : rightAnodyneExtensions ((Over.pullback r).map f).left := hr f hb
  have hSq : t ≫ (asIso (pullback.snd (𝟙 Y) r)).inv =
      hPb.flip.isoPullback.hom ≫ ((Over.pullback r).map f).left := by
    apply (cancel_mono (pullback.snd (𝟙 Y) r)).1
    rw [Category.assoc]
    have hInv : (asIso (pullback.snd (𝟙 Y) r)).inv ≫ pullback.snd (𝟙 Y) r = 𝟙 B :=
      (asIso (pullback.snd (𝟙 Y) r)).inv_hom_id
    rw [hInv, Category.comp_id, Category.assoc]
    change t = hPb.flip.isoPullback.hom ≫
      (pullback.map b r (𝟙 Y) r b (𝟙 B) (𝟙 Y) (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) ≫
      pullback.snd (𝟙 Y) r
    rw [pullback.lift_snd, Category.comp_id, hPb.flip.isoPullback_hom_snd]
  have hIso : Arrow.mk t ≅ Arrow.mk ((Over.pullback r).map f).left :=
    Arrow.isoMk hPb.flip.isoPullback (asIso (pullback.snd (𝟙 Y) r)).symm hSq.symm
  exact (rightAnodyneExtensions.arrow_mk_iso_iff hIso).2 hPbRA

private theorem leftAnodyneExtensions_whiskerLeft_local (K : SSet.{v}) {A B : SSet.{v}}
    {j : A ⟶ B} (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions (K ◁ j) := by
  let botK : SSet.{v} := (⊥ : K.Subcomplex)
  have hInit (X : SSet.{v}) : Limits.IsInitial (botK ⊗ X) :=
    Limits.IsInitial.ofUniqueHom
      (fun Y ↦ { app := fun _ ↦ ↾fun z ↦ False.elim z.1.2
                 naturality := fun _ _ _ ↦ by
                   apply ConcreteCategory.hom_ext; intro z; exact False.elim z.1.2 })
      (fun _ _ ↦ by
        apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro z
        exact False.elim z.1.2)
  let sq : (curriedTensor SSet.{v}).PushoutObjObj (⊥ : K.Subcomplex).ι j :=
    { pt := K ⊗ A
      inl := 𝟙 (K ⊗ A)
      inr := (hInit B).to (K ⊗ A)
      isPushout := ⟨⟨(hInit A).hom_ext _ _⟩, ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦ s.inl) (fun _ ↦ Category.id_comp _) (fun _ ↦ (hInit B).hom_ext _ _)
        (fun _ _ hm _ ↦ by simpa using hm)⟩⟩ }
  have hι : sq.ι = K ◁ j := by
    apply sq.isPushout.hom_ext
    · exact sq.inl_ι.trans (Category.id_comp _).symm
    · exact (hInit B).hom_ext _ _
  rw [← hι]
  exact leftAnodyneExtensions_cartesianPushoutProduct hj sq

private theorem leftAnodyneExtensions_whiskerRight_local (K : SSet.{v}) {A B : SSet.{v}}
    {j : A ⟶ B} (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions (j ▷ K) := by
  have hIso : Arrow.mk (j ▷ K) ≅ Arrow.mk (K ◁ j) :=
    Arrow.isoMk (β_ A K) (β_ B K) (by simp)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hIso).2
    (leftAnodyneExtensions_whiskerLeft_local K hj)

private theorem isFinal_of_rlp_monomorphisms_point {J : SSet.{v}}
    (hJ : (monomorphisms SSet.{v}).rlp (stdSimplex.isTerminalObj₀.from J)) (w : J _⦋0⦌) :
    IsFinal J w := by
  intro n f _
  have sq : CommSq f (∂Δ[n + 1] : (Δ[n + 1] : SSet.{v}).Subcomplex).ι
      (stdSimplex.isTerminalObj₀.from J) (stdSimplex.isTerminalObj₀.from Δ[n + 1]) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨L⟩ := ((hJ _ (inferInstance : Mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{v}).Subcomplex).ι)).sq_hasLift sq).exists_lift
  exact ⟨L.l, L.fac_left⟩

/-! ### Section 1: General left-fibration covariant zigzag helpers -/

/-- Pullback of a `LeftFibrationCovariantZigzag` along any map `f : B ⟶ S`. -/
theorem leftFibrationCovariantZigzag_pullback {S B : SSet.{v}} {P Q : Over S} (f : B ⟶ S)
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.pullback f).obj P) ((Over.pullback f).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, a, ha⟩ := h
    have hp' := leftFibrations.of_isPullback (IsPullback.of_hasPullback P.hom f) hp
    have hq' := leftFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom f) hq
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback f).map a) hp' hq' fun v ↦ ?_
    have hfib := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences a hp hq ha
      (v ≫ f)
    let e := pullbackLeftPullbackSndIso P.hom f v
    let d := pullbackLeftPullbackSndIso Q.hom f v
    have hfac : ((Over.pullback v).map ((Over.pullback f).map a)).left ≫ d.hom =
        e.hom ≫ ((Over.pullback (v ≫ f)).map a).left := by
      dsimp only [e, d, pullbackLeftPullbackSndIso]
      apply pullback.hom_ext <;> simp [Category.assoc]
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom).1
    rw [hfac, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hfib

/-- Public covariant zigzag between `fixedSourceArrowsTarget x` and
`simplicialUndercategoryProjection (SSet.const x)`. -/
theorem fixedSource_zigzag_pointUnder_public {C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget x))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) := by
  let f : Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ⟶
      Over.mk (fixedSourceArrowsTarget x) :=
    Over.homMk (undercategoryToFixedSource rfl) (undercategoryToFixedSource_projection rfl)
  have hf : SSet.categoricalEquivalences f.left := SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared
      (SSet.const (X := Δ[0]) x)).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := leftFibrations_fixedSourceArrowsTarget x
  exact Relation.EqvGen.symm _ _
    (LeftFibrationCovariantZigzag.of_vertexFibres f hp hq fun v ↦
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf))

private theorem isPullback_coherentIso_fiber {S E X : SSet.{v}} (p : X ⟶ E)
    (H : S ⊗ coherentIso.{v} ⟶ E) (f : S ⟶ E) (t : coherentIso.{v} _⦋0⦌)
    (ht : lift (𝟙 S) (SSet.const t) ≫ H = f)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (hsEq : s = SSet.const (SSet.yonedaEquiv s)) :
    let J := coherentIso.{v}
    let i_t : S ⟶ S ⊗ J := lift (𝟙 S) (SSet.const t)
    let ι_t : pullback p f ⟶ pullback p H :=
      pullback.lift (pullback.fst p f) (pullback.snd p f ≫ i_t)
        (by rw [Category.assoc, ht]; exact pullback.condition)
    let inc_t : pullback (pullback.snd p f) s ⟶
        pullback (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J)) :=
      pullback.lift (pullback.fst (pullback.snd p f) s ≫ ι_t) (SSet.const t) (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_fst,
            Category.comp_id, pullback.condition, hsEq, SSet.comp_const, Category.assoc, lift_fst,
            SSet.comp_const, SSet.yonedaEquiv_const]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_snd,
            SSet.comp_const, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id])
    IsPullback inc_t (pullback.snd (pullback.snd p f) s)
      (pullback.snd (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J)))
      (SSet.const t : (Δ[0] : SSet.{v}) ⟶ J) := by
  intro J i_t ι_t inc_t
  have hsConst : ∀ {A : SSet.{v}} (m : A ⟶ (Δ[0] : SSet.{v})),
      m ≫ s = SSet.const (SSet.yonedaEquiv s) := fun m ↦ by
    conv_lhs => rw [hsEq]
    exact SSet.comp_const _ _
  refine ⟨⟨by rw [pullback.lift_snd, SSet.comp_const]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift
      (pullback.lift (c.fst ≫ pullback.fst _ _ ≫ pullback.fst p H)
        (c.snd ≫ s) (by
          have h3' : c.fst ≫ pullback.fst (pullback.snd p H) _ ≫ pullback.snd p H =
              c.snd ≫ s ≫ i_t := by
            rw [pullback.condition, ← Category.assoc, c.condition, Category.assoc]
            dsimp only [i_t]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const,
                Category.assoc, Category.assoc, lift_fst, Category.comp_id]
              exact (hsConst c.snd).symm
            · simp only [Category.assoc, lift_snd, Category.comp_id, SSet.comp_const]
          change ((c.fst ≫ pullback.fst _ _) ≫ pullback.fst p H) ≫ p = (c.snd ≫ s) ≫ f
          rw [← ht, Category.assoc, Category.assoc, ← Category.assoc (c.snd ≫ s), Category.assoc c.snd,
            show lift (𝟙 S) (SSet.const t) = i_t from rfl, ← h3',
            Category.assoc, Category.assoc, pullback.condition]))
      c.snd (pullback.lift_snd _ _ _))
    (fun c ↦ by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp [inc_t, ι_t, Category.assoc]
        · simp only [inc_t, ι_t, i_t, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
          rw [pullback.lift_snd_assoc]
          conv_rhs => rw [pullback.condition, ← Category.assoc, c.condition, Category.assoc]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, lift_fst, Category.comp_id,
              Category.assoc, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
            exact hsConst c.snd
          · simp only [Category.assoc, lift_snd, Category.comp_id, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, c.condition, SSet.comp_const])
    (fun c ↦ pullback.lift_snd _ _ _)
    (fun c m h1' h2' ↦ by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have h := congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst p H) h1'
          simpa [inc_t, ι_t, Category.assoc] using h
        · have hL : m ≫ pullback.fst (pullback.snd p f) s ≫ pullback.snd p f = c.snd ≫ s := by
            rw [pullback.condition, ← Category.assoc, h2']
          conv_rhs => rw [pullback.lift_fst, pullback.lift_snd]
          exact hL
      · rw [pullback.lift_snd]; exact h2')⟩⟩

private theorem rlp_monomorphisms_coherentIso :
    (monomorphisms SSet.{v}).rlp (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}) := by
  have := coherentIso_kanComplex.{v}
  have : HomotopicalAlgebra.Fibration (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}) := by
    let eT : (Δ[0] : SSet.{v}) ≅ ⊤_ SSet.{v} :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    rw [show stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v} =
      terminal.from SSet.coherentIso.{v} ≫ eT.inv from stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences
    (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}) coherentIso_isWeaklyContractible

private theorem isFinal_coherentIso (w : SSet.coherentIso.{v} _⦋0⦌) :
    IsFinal SSet.coherentIso.{v} w :=
  isFinal_of_rlp_monomorphisms_point rlp_monomorphisms_coherentIso w

private theorem isInitial_coherentIso (w : SSet.coherentIso.{v} _⦋0⦌) :
    IsInitial SSet.coherentIso.{v} w := by
  have hRlpOp : (monomorphisms SSet.{v}).rlp
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}.op) := by
    have h1 : (monomorphisms SSet.{v}).rlp
        (SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v})) :=
      (rlp_monomorphisms_op_iff _).2 rlp_monomorphisms_coherentIso
    have hIso : Arrow.mk (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}.op) ≅
        Arrow.mk (SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v})) :=
      Arrow.isoMk (Iso.refl SSet.coherentIso.{v}.op) (stdSimplex.opIso ⦋0⦌).symm
        (by
          have hT : Limits.IsTerminal ((Δ[0] : SSet.{v}).op) :=
            stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
          exact hT.hom_ext _ _)
    exact ((monomorphisms SSet.{v}).rlp.arrow_mk_iso_iff hIso).2 h1
  exact (isInitial_iff_isFinal_op w).2 (isFinal_of_rlp_monomorphisms_point hRlpOp _)

private theorem toKanHomotopyCategory_map_ι0_eq_ι1 (A : SSet.{v}) :
    toKanHomotopyCategory.{v}.map (SSet.ι₀ (X := A)) =
      toKanHomotopyCategory.{v}.map (SSet.ι₁ (X := A)) := by
  let Q := toKanHomotopyCategory.{v}
  have hι0_anod : anodyneExtensions (SSet.ι₀ (X := A)) :=
    leftAnodyneExtensions_le_anodyneExtensions _ (by
      have hEq : SSet.ι₀ (X := A) =
          lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
            (_ ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      rw [hEq]
      have : IsIso (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from _)) := isIso_lift_id_point_local _
      exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
        (leftAnodyneExtensions_whiskerLeft_local _ leftAnodyneExtensions_initialEndpoint))
  have : IsIso (Q.map (SSet.ι₀ (X := A))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions hι0_anod)
  have hComp : Q.map (SSet.ι₀ (X := A)) ≫ Q.map (fst A (Δ[1] : SSet.{v})) = 𝟙 _ := by
    rw [← Q.map_comp, SSet.ι₀_fst, Q.map_id]
  have hCompIso : IsIso (Q.map (SSet.ι₀ (X := A)) ≫ Q.map (fst A (Δ[1] : SSet.{v}))) := by
    rw [hComp]; infer_instance
  have : IsIso (Q.map (fst A (Δ[1] : SSet.{v}))) :=
    IsIso.of_isIso_comp_left (Q.map (SSet.ι₀ (X := A))) _
  apply (cancel_mono (Q.map (fst A (Δ[1] : SSet.{v})))).1
  rw [← Q.map_comp, ← Q.map_comp, SSet.ι₀_fst, SSet.ι₁_fst]

/-- Pulling back a left fibration along homotopic maps into a quasicategory gives covariantly
equivalent left fibrations. -/
theorem leftFibrationCovariantZigzag_pullback_of_areHomotopic {S E : SSet.{v}} [E.Quasicategory]
    {X : SSet.{v}} {p : X ⟶ E} (hp : leftFibrations p) {f g : S ⟶ E} (h : AreHomotopic f g) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd p f))
      (Over.mk (pullback.snd p g)) := by
  have := coherentIso_kanComplex.{v}
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let J := SSet.coherentIso.{v}
  let i₀ : S ⟶ S ⊗ J := lift (𝟙 S) (SSet.const SSet.coherentIso.x₀)
  let i₁ : S ⟶ S ⊗ J := lift (𝟙 S) (SSet.const SSet.coherentIso.x₁)
  have hFinJ (w : J _⦋0⦌) : IsFinal J w := isFinal_coherentIso w
  have hInitJ (w : J _⦋0⦌) : IsInitial J w := isInitial_coherentIso w
  let P_H := pullback p H
  have hLF_H : leftFibrations (pullback.snd p H) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p H) hp
  let P₀ := pullback p f
  let P₁ := pullback p g
  have hLF₀ : leftFibrations (pullback.snd p f) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp
  have hLF₁ : leftFibrations (pullback.snd p g) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p g) hp
  -- Lift `P₀ ⊗ J ⟶ P_H` over `S ⊗ J` using left-anodyne `P₀ ≅ P₀ × {x₀} ↪ P₀ × J`!
  let ι₀ : P₀ ⟶ P_H := pullback.lift (pullback.fst p f) (pullback.snd p f ≫ i₀)
    (by rw [Category.assoc, h0, pullback.condition])
  let j₀ : P₀ ⟶ P₀ ⊗ J := lift (𝟙 P₀) (SSet.const SSet.coherentIso.x₀)
  have hj₀_anod : leftAnodyneExtensions j₀ := by
    have hPt : leftAnodyneExtensions (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J) :=
      (hInitJ SSet.coherentIso.x₀).leftAnodyneExtensions_point
    have hProd : leftAnodyneExtensions (P₀ ◁ (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J)) :=
      leftAnodyneExtensions_whiskerLeft_local P₀ hPt
    have hIso : j₀ = lift (𝟙 P₀) (stdSimplex.isTerminalObj₀.from P₀) ≫
        (P₀ ◁ (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [j₀, SSet.comp_const]
    rw [hIso]
    have : IsIso (lift (𝟙 P₀) (stdSimplex.isTerminalObj₀.from P₀)) := isIso_lift_id_point_local P₀
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _) hProd
  have sq : CommSq ι₀ j₀ (pullback.snd p H) (pullback.snd p f ▷ J) := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₀, j₀, i₀]
    · simp [ι₀, j₀, i₀, SSet.comp_const]⟩
  obtain ⟨L⟩ := ((hj₀_anod _ hLF_H).sq_hasLift sq).exists_lift
  let L_H : P₀ ⊗ J ⟶ P_H := L.l
  -- Restrict `L_H` to `x₁` to get `θ : P₀ ⟶ P₁` over `S`!
  let θ_left : P₀ ⟶ P₁ :=
    pullback.lift (lift (𝟙 P₀) (SSet.const SSet.coherentIso.x₁) ≫ L_H ≫ pullback.fst p H)
      (pullback.snd p f) (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc L_H,
          L.fac_right, ← Category.assoc]
        have hEq : lift (𝟙 P₀) (SSet.const SSet.coherentIso.x₁) ≫ (pullback.snd p f ▷ J) =
            pullback.snd p f ≫ i₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, Category.id_comp,
              Category.assoc, lift_fst, Category.comp_id]
          · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd,
              SSet.comp_const]
        rw [hEq, Category.assoc, h1])
  let θ : Over.mk (pullback.snd p f) ⟶ Over.mk (pullback.snd p g) :=
    Over.homMk θ_left (pullback.lift_snd _ _ _)
  -- Prove `θ` is a pointwise geometric equivalence on every fiber over `s : Δ[0] ⟶ S`!
  refine LeftFibrationCovariantZigzag.of_vertexFibres θ hLF₀ hLF₁ fun s ↦ ?_
  have hsEq : s = SSet.const (SSet.yonedaEquiv s) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  -- Over `s`, `pullback P_H (s ▷ J) ⟶ J` is a left fibration over a contractible Kan complex `J`!
  let q_s := pullback.snd (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J))
  have hLF_s : leftFibrations q_s :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_H
  have hSmooth_s : smoothMaps q_s := (isSmooth_iff_smoothMaps _).1
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hLF_s))
  -- Both `{x₀} ↪ J` and `{x₁} ↪ J` are right anodyne (since `x₀`, `x₁` are final in `J`),
  -- so both fiber inclusions `P₀_s ↪ P_H_s` and `P₁_s ↪ P_H_s` are geometric weak equivalences!
  have hRA (w : J _⦋0⦌) : rightAnodyneExtensions (SSet.const w : (Δ[0] : SSet.{v}) ⟶ J) :=
    (hFinJ w).rightAnodyneExtensions_point
  let inc₀ : pullback (pullback.snd p f) s ⟶
      pullback (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J)) :=
    pullback.lift (pullback.fst (pullback.snd p f) s ≫ ι₀)
      (SSet.const SSet.coherentIso.x₀) (by
        dsimp only [ι₀, i₀]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_fst,
            Category.comp_id, pullback.condition, hsEq, SSet.comp_const, Category.assoc, lift_fst,
            SSet.comp_const, SSet.yonedaEquiv_const]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_snd,
            SSet.comp_const, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id])
  let inc₁ : pullback (pullback.snd p g) s ⟶
      pullback (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J)) :=
    pullback.lift (pullback.fst (pullback.snd p g) s ≫
        pullback.lift (pullback.fst p g) (pullback.snd p g ≫ i₁)
          (by rw [Category.assoc, h1, pullback.condition]))
      (SSet.const SSet.coherentIso.x₁) (by
        dsimp only [i₁]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_fst,
            Category.comp_id, pullback.condition, hsEq, SSet.comp_const, Category.assoc, lift_fst,
            SSet.comp_const, SSet.yonedaEquiv_const]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, lift_snd,
            SSet.comp_const, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id])
  have hsConst : ∀ {A : SSet.{v}} (m : A ⟶ (Δ[0] : SSet.{v})),
      m ≫ s = SSet.const (SSet.yonedaEquiv s) := fun m ↦ by
    conv_lhs => rw [hsEq]
    exact SSet.comp_const _ _
  have hPb0 : IsPullback inc₀ (pullback.snd (pullback.snd p f) s) q_s
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ J) :=
    isPullback_coherentIso_fiber p H f SSet.coherentIso.x₀ h0 s hsEq
  have hPb1 : IsPullback inc₁ (pullback.snd (pullback.snd p g) s) q_s
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ J) :=
    isPullback_coherentIso_fiber p H g SSet.coherentIso.x₁ h1 s hsEq
  have hInc₀_geom : simplicialGeometricWeakEquivalences inc₀ :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_of_isPullback_smoothMaps hPb0 hSmooth_s (hRA SSet.coherentIso.x₀)))
  have hInc₁_geom : simplicialGeometricWeakEquivalences inc₁ :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_of_isPullback_smoothMaps hPb1 hSmooth_s (hRA SSet.coherentIso.x₁)))
  -- Build a `Δ[1]`-homotopy in `pullback (pullback.snd p H) (s ▷ J)` from `inc₀` to `θ_s ≫ inc₁` using `L_H`!
  obtain ⟨eJ, he0, he1⟩ := (hFinJ SSet.coherentIso.x₁).exists_hom SSet.coherentIso.x₀
  let eJMap : (Δ[1] : SSet.{v}) ⟶ J := SSet.yonedaEquiv.symm eJ
  have heJ0 : stdSimplex.δ (1 : Fin 2) ≫ eJMap = SSet.const SSet.coherentIso.x₀ := by
    apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]; exact he0
  have heJ1 : stdSimplex.δ (0 : Fin 2) ≫ eJMap = SSet.const SSet.coherentIso.x₁ := by
    apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]; exact he1
  have hι0_snd : SSet.ι₀ (X := pullback (pullback.snd p f) s) ≫ snd _ (Δ[1] : SSet.{v}) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]; exact lift_snd _ _
  have hι1_snd : SSet.ι₁ (X := pullback (pullback.snd p f) s) ≫ snd _ (Δ[1] : SSet.{v}) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]; exact lift_snd _ _
  let H_s : (pullback (pullback.snd p f) s) ⊗ (Δ[1] : SSet.{v}) ⟶
      pullback (pullback.snd p H) (lift (SSet.const (SSet.yonedaEquiv s)) (𝟙 J)) :=
    pullback.lift
      ((pullback.fst (pullback.snd p f) s ⊗ₘ eJMap) ≫ L_H)
      (snd _ Δ[1] ≫ eJMap) (by
        rw [Category.assoc, L.fac_right]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, tensorHom_fst, Category.assoc,
            pullback.condition, Category.assoc, Category.assoc, lift_fst, SSet.comp_const,
            hsConst _, SSet.comp_const]
          exact (SSet.comp_const _ _).symm
        · rw [Category.assoc, whiskerRight_snd, tensorHom_snd, Category.assoc, Category.assoc,
            lift_snd, Category.comp_id])
  have hHs0 : SSet.ι₀ ≫ H_s = inc₀ := by
    apply pullback.hom_ext
    · simp only [H_s, inc₀, Category.assoc, pullback.lift_fst]
      have hL0 : SSet.ι₀ ≫ (pullback.fst (pullback.snd p f) s ⊗ₘ eJMap) =
          pullback.fst (pullback.snd p f) s ≫ j₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [j₀]
          rw [Category.assoc, tensorHom_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp,
            Category.assoc, lift_fst, Category.comp_id]
        · dsimp only [j₀]
          rw [Category.assoc, tensorHom_snd, ← Category.assoc, hι0_snd, Category.assoc, heJ0,
            SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
      rw [← Category.assoc, hL0, Category.assoc, L.fac_left]
    · simp only [H_s, inc₀, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, hι0_snd, Category.assoc, heJ0, SSet.comp_const]
  have hHs1 : SSet.ι₁ ≫ H_s = ((Over.pullback s).map θ).left ≫ inc₁ := by
    have hL1 : SSet.ι₁ ≫ (pullback.fst (pullback.snd p f) s ⊗ₘ eJMap) =
        pullback.fst (pullback.snd p f) s ≫ lift (𝟙 P₀) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, SSet.ι₁_fst, Category.id_comp,
          Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, hι1_snd, Category.assoc, heJ1,
          SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
    have hPbFst : ((Over.pullback s).map θ).left ≫ pullback.fst (pullback.snd p g) s =
        pullback.fst (pullback.snd p f) s ≫ θ_left :=
      pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [H_s, inc₁, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc (((Over.pullback s).map θ).left), hPbFst, Category.assoc,
          show θ_left ≫ pullback.fst p g =
            lift (𝟙 P₀) (SSet.const SSet.coherentIso.x₁) ≫ L_H ≫ pullback.fst p H from
            pullback.lift_fst _ _ _,
          ← Category.assoc (pullback.fst (pullback.snd p f) s), ← hL1, Category.assoc]
      · simp only [H_s, inc₁, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
        rw [L.fac_right, ← Category.assoc (((Over.pullback s).map θ).left), hPbFst,
          Category.assoc, ← Category.assoc θ_left,
          show θ_left ≫ pullback.snd p g = pullback.snd p f from pullback.lift_snd _ _ _,
          ← Category.assoc SSet.ι₁, hL1, Category.assoc]
        dsimp only [i₁]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, whiskerRight_fst, Category.assoc, lift_fst_assoc,
            Category.id_comp, Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, Category.assoc, whiskerRight_snd, lift_snd, Category.assoc,
            Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · simp only [H_s, inc₁, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, hι1_snd, Category.assoc, heJ1, SSet.comp_const, SSet.comp_const]
  -- Cancel `inc₁` in `toKanHomotopyCategory`!
  let Q := toKanHomotopyCategory.{v}
  have hQeq : Q.map inc₀ = Q.map (((Over.pullback s).map θ).left ≫ inc₁) := by
    rw [← hHs0, ← hHs1, Q.map_comp, Q.map_comp,
      toKanHomotopyCategory_map_ι0_eq_ι1 (pullback (pullback.snd p f) s)]
  have : IsIso (Q.map inc₀) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hInc₀_geom
  have : IsIso (Q.map inc₁) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hInc₁_geom
  have hQcomp : IsIso (Q.map ((Over.pullback s).map θ).left ≫ Q.map inc₁) := by
    rw [← Q.map_comp, ← hQeq]; infer_instance
  have hQθ : IsIso (Q.map ((Over.pullback s).map θ).left) :=
    IsIso.of_isIso_comp_right _ (Q.map inc₁)
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hQθ

/-- Isomorphic vertices of a quasicategory have covariantly equivalent point undercategories. -/
theorem leftFibrationCovariantZigzag_pointUnder_of_iso {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) y))) := by
  let px := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  let py := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) y)
  have hpx : leftFibrations px := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpy : leftFibrations py := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have : (simplicialUndercategory (SSet.const (X := Δ[0]) x)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (SSet.const (X := Δ[0]) y)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hex (z : C _⦋0⦌) :
      ∃ iz : (simplicialUndercategory (SSet.const (X := Δ[0]) z)) _⦋0⦌,
        IsInitial _ iz ∧
          (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)).app (op ⦋0⦌) iz = z := by
    let e := (simplicialUndercategoryIsoShared (SSet.const (X := Δ[0]) z)).symm
    let iz := e.hom.app (op ⦋0⦌) (pointUndercategoryIdentity z)
    have hInit : IsInitial (simplicialUndercategory (SSet.const (X := Δ[0]) z)) iz := by
      change IsFinal _ (SSet.opObjEquiv.symm iz)
      exact (isInitial_pointUndercategoryIdentity z).map_iso (SSet.opFunctor.mapIso e)
    refine ⟨iz, hInit, ?_⟩
    have h1 := ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryIsoShared_projection (SSet.const z)) (op ⦋0⦌)) iz
    have h2 : (simplicialUndercategoryIsoShared (SSet.const z)).hom.app (op ⦋0⦌) iz =
        pointUndercategoryIdentity z :=
      ConcreteCategory.congr_hom (congr_app (simplicialUndercategoryIsoShared _).inv_hom_id (op ⦋0⦌)) _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h2] at h1
    rw [← h1]
    exact joinExtensionsProjection_app_identity z
  obtain ⟨ix, hix_init, hix_proj⟩ := hex x
  obtain ⟨iy, hiy_init, hiy_proj⟩ := hex y
  obtain ⟨f, hf⟩ := homMk_surjective_local e.hom
  have hf_iso : IsIso (HomotopyCategory.homMk f) := hf.symm ▸ inferInstanceAs (IsIso e.hom)
  have sq : CommSq (SSet.const ix : (Δ[0] : SSet.{v}) ⟶ _) (stdSimplex.δ (1 : Fin 2)) px
      (SSet.yonedaEquiv.symm f.edge) := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, hix_proj, f.src_eq]⟩
  obtain ⟨L⟩ := ((leftAnodyneExtensions_initialEndpoint _ hpx).sq_hasLift sq).exists_lift
  let wy := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L.l)
  let ftilde : (simplicialUndercategory (SSet.const (X := Δ[0]) x)).Edge ix wy :=
    Edge.mk (SSet.yonedaEquiv L.l)
      (by
        have h := congrArg SSet.yonedaEquiv L.fac_left
        rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h
        exact h)
      (by dsimp only [wy]; rw [stdSimplex.yonedaEquiv_δ_comp])
  have hwy_proj : px.app (op ⦋0⦌) wy = y := by
    have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) L.fac_right
    rw [← Category.assoc, SSet.yonedaEquiv_comp] at h
    conv_rhs at h => rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact h.trans f.tgt_eq
  have hMapEq : HomotopyCategory.homMk (ftilde.map px) =
      (eqToIso (congrArg HomotopyCategory.mk hix_proj)).hom ≫ HomotopyCategory.homMk f ≫
        (eqToIso (congrArg HomotopyCategory.mk hwy_proj)).inv := by
    have hEdge : (ftilde.map px).edge = f.edge := by
      rw [ftilde.map_edge]
      change px.app (op ⦋1⦌) (SSet.yonedaEquiv L.l) = f.edge
      rw [← SSet.yonedaEquiv_comp, L.fac_right, Equiv.apply_symm_apply]
    have hEdgeEq : ∀ {x' y' : C _⦋0⦌} (g : C.Edge x' y') (hx : x' = x) (hy : y' = y),
        g.edge = f.edge →
        HomotopyCategory.homMk g =
          (eqToIso (congrArg HomotopyCategory.mk hx)).hom ≫ HomotopyCategory.homMk f ≫
            (eqToIso (congrArg HomotopyCategory.mk hy)).inv := by
      rintro _ _ g rfl rfl hge
      simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
      exact congrArg HomotopyCategory.homMk (Edge.ext hge)
    exact hEdgeEq (ftilde.map px) hix_proj hwy_proj hEdge
  have hftilde_iso : IsIso (HomotopyCategory.homMk ftilde) :=
    isIso_homMk_of_isLeftFibration px (isLeftFibration_simplicialUndercategoryProjection _) ftilde
      (by rw [hMapEq]; infer_instance)
  have hwy_init : IsInitial _ wy :=
    (SimplicialMap.isHInitial_iff_isInitial wy).1
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        (asIso (HomotopyCategory.homMk ftilde))).1
        ((SimplicialMap.isHInitial_iff_isInitial ix).2 hix_init))
  obtain ⟨v, hv⟩ := exists_covariantHEquivalences_of_initialVertices (P := Over.mk py) (Q := Over.mk px)
    hpx (hiy_proj.trans hwy_proj.symm) hiy_init hwy_init
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hpy, hpx, v, hv⟩)

/-! ### Section 2: Cartesian cylinder transport on `fixedSourceArrowsTarget t₀` -/

/-- Order-preserving map `(s, t, x) ↦ if s = 0 then inl x else inr t` sending
`Δ¹ × (Δ¹ × Δⁿ)` into the join `Δⁿ ⋆ Δ¹`. -/
private def doubleCylinderOrdinal {n : ℕ} :
    (Fin 2 × (Fin 2 × Fin (n + 1))) →o Fin (n + 1 + 2) where
  toFun j :=
    if j.1 = 0 then (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom j.2.2
    else (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom j.2.1
  monotone' := by
    intro a b h
    by_cases hb : b.1 = 0
    · have ha : a.1 = 0 := le_antisymm (hb ▸ h.1) (Fin.zero_le _)
      simpa only [ha, hb, ite_true] using
        (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom.monotone h.2.2
    · by_cases ha : a.1 = 0
      · simp only [ha, hb, ite_true, ite_false, AugmentedSimplexCategory.inl'_eval,
          AugmentedSimplexCategory.inr'_eval, Fin.le_def]
        change a.2.2.val ≤ n + 1 + b.2.1.val
        have hlt : a.2.2.val < n + 1 := a.2.2.isLt
        omega
      · simpa only [ha, hb, ite_false] using
          (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom.monotone h.2.1

/-- Simplicial map `Δ¹ ⊗ (Δ¹ ⊗ Δⁿ) ⟶ Δⁿ ⋆ Δ¹` interpolating between the two endpoint
`cylinderToSuffixPointJoin` collapses. -/
private def doubleCylinderToEdgeJoin (n : ℕ) :
    ((Δ[1] : SSet.{v}) ⊗ ((Δ[1] : SSet.{v}) ⊗ Δ[n])) ⟶ simplicialJoin (Δ[n] : SSet.{v}) Δ[1] :=
  { app := fun _ ↦ ↾fun z ↦ SSet.stdSimplex.objMk
      (doubleCylinderOrdinal.comp
        ((SSet.stdSimplex.asOrderHom z.1).prod
          ((SSet.stdSimplex.asOrderHom z.2.1).prod (SSet.stdSimplex.asOrderHom z.2.2))))
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro _; rfl } ≫
    (simplicialJoinStdIso n 1).inv

private theorem doubleCylinderToEdgeJoin_naturality {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Δ[1] : SSet.{v}) ◁ ((Δ[1] : SSet.{v}) ◁ stdSimplex.map k)) ≫ doubleCylinderToEdgeJoin n =
      doubleCylinderToEdgeJoin m ≫ simplicialJoinBifunctor.map (stdSimplex.map k ×ₘ 𝟙 Δ[1]) := by
  apply (cancel_mono (simplicialJoinStdIso n 1).hom).1
  simp only [doubleCylinderToEdgeJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show (𝟙 (Δ[1] : SSet.{v})) = stdSimplex.map (𝟙 ⦋1⦌) from (stdSimplex.map_id ⦋1⦌).symm,
    simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
  have hl := AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋1⦌) (y₂ := .of ⦋1⦌) k (𝟙 ⦋1⦌)
  have hr := AugmentedSimplexCategory.inr_comp_tensorHom
    (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋1⦌) (y₂ := .of ⦋1⦌) k (𝟙 ⦋1⦌)
  apply SSet.hom_ext; rintro ⟨⟨r⟩⟩; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.ext; intro i
  change doubleCylinderOrdinal (z.1 i, z.2.1 i, k.toOrderHom (z.2.2 i)) =
    (AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom (doubleCylinderOrdinal (z.1 i, z.2.1 i, z.2.2 i))
  have h01 : z.1 i = 0 ∨ z.1 i = 1 := by
    generalize z.1 i = a; fin_cases a <;> decide
  rcases h01 with hs | hs
  · apply Fin.ext
    dsimp only [doubleCylinderOrdinal, OrderHom.coe_mk]
    rw [hs]
    exact (congrArg (fun a ↦ (a.toOrderHom (z.2.2 i)).val) hl).symm
  · apply Fin.ext
    dsimp only [doubleCylinderOrdinal, OrderHom.coe_mk]
    rw [hs]
    exact (congrArg (fun a ↦ (a.toOrderHom (z.2.1 i)).val) hr).symm

private theorem doubleCylinderToEdgeJoin_zero (n : ℕ) :
    leftCylinderEndpoint 0 ((Δ[1] : SSet.{v}) ⊗ Δ[n]) ≫ doubleCylinderToEdgeJoin n =
      snd (Δ[1] : SSet.{v}) Δ[n] ≫ simplicialJoinInl Δ[n] Δ[1] := by
  apply (cancel_mono (simplicialJoinStdIso n 1).hom).1
  rw [doubleCylinderToEdgeJoin, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.hom_ext; rintro ⟨⟨r⟩⟩; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.ext; intro i; rfl

private theorem doubleCylinderToEdgeJoin_one (n : ℕ) :
    leftCylinderEndpoint 1 ((Δ[1] : SSet.{v}) ⊗ Δ[n]) ≫ doubleCylinderToEdgeJoin n =
      fst (Δ[1] : SSet.{v}) Δ[n] ≫ simplicialJoinInr Δ[n] Δ[1] := by
  apply (cancel_mono (simplicialJoinStdIso n 1).hom).1
  rw [doubleCylinderToEdgeJoin, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.hom_ext; rintro ⟨⟨r⟩⟩; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.ext; intro i; rfl

private theorem doubleCylinderToEdgeJoin_endpoint (n : ℕ) (j : Fin 2) :
    ((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) ≫ doubleCylinderToEdgeJoin n =
      cylinderToSuffixPointJoin n ≫
        simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev) := by
  apply (cancel_mono (simplicialJoinStdIso n 1).hom).1
  have h0 : leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫
      (((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) ≫ doubleCylinderToEdgeJoin n) =
      leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫
      (cylinderToSuffixPointJoin n ≫ simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) := by
    have hL : leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫
        ((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) =
        leftCylinderEndpoint j Δ[n] ≫ leftCylinderEndpoint 0 ((Δ[1] : SSet.{v}) ⊗ Δ[n]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hL, Category.assoc, doubleCylinderToEdgeJoin_zero n,
      ← Category.assoc, leftCylinderEndpoint, lift_snd, Category.id_comp]
    calc
      simplicialJoinInl (Δ[n] : SSet.{v}) Δ[1]
        = 𝟙 (Δ[n] : SSet.{v}) ≫ simplicialJoinInl Δ[n] Δ[1] := (Category.id_comp _).symm
      _ = simplicialJoinInl Δ[n] Δ[0] ≫
            simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev) :=
          (simplicialJoinInl_naturality (𝟙 Δ[n]) (stdSimplex.δ j.rev)).symm
      _ = (leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫ cylinderToSuffixPointJoin n) ≫
            simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev) := by
          rw [(cylinderToSuffixPointJoin_endpoints n).1]; rfl
      _ = leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫
            (cylinderToSuffixPointJoin n ≫
              simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) :=
          Category.assoc _ _ _
  have h1 : leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫
      (((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) ≫ doubleCylinderToEdgeJoin n) =
      leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫
      (cylinderToSuffixPointJoin n ≫ simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) := by
    have hL : leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫
        ((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) =
        leftCylinderEndpoint j Δ[n] ≫ leftCylinderEndpoint 1 ((Δ[1] : SSet.{v}) ⊗ Δ[n]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hL, Category.assoc, doubleCylinderToEdgeJoin_one n,
      ← Category.assoc, leftCylinderEndpoint, lift_fst]
    have hj : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[n] : SSet.{v}) ⟶ Δ[1]) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ stdSimplex.δ j.rev := by
      apply SSet.hom_ext; rintro ⟨⟨r⟩⟩; apply ConcreteCategory.hom_ext; intro z
      apply stdSimplex.ext; intro i; fin_cases j <;> rfl
    calc
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[n] : SSet.{v}) ⟶ Δ[1]) ≫
          simplicialJoinInr Δ[n] Δ[1]
        = (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ stdSimplex.δ j.rev) ≫
            simplicialJoinInr Δ[n] Δ[1] := by rw [hj]
      _ = SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
            (stdSimplex.δ j.rev ≫ simplicialJoinInr Δ[n] Δ[1]) := Category.assoc _ _ _
      _ = SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
            (simplicialJoinInr Δ[n] Δ[0] ≫
              simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) := by
          rw [← simplicialJoinInr_naturality (𝟙 Δ[n]) (stdSimplex.δ j.rev)]
      _ = (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ simplicialJoinInr Δ[n] Δ[0]) ≫
            simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev) := (Category.assoc _ _ _).symm
      _ = (leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫ cylinderToSuffixPointJoin n) ≫
            simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev) := by
          rw [(cylinderToSuffixPointJoin_endpoints n).2]; rfl
      _ = leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫
            (cylinderToSuffixPointJoin n ≫
              simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) :=
          Category.assoc _ _ _
  -- Two maps into `Δ[n + 2]` are equal iff they agree on every vertex of `Δ[1] ⊗ Δ[n]`!
  let a := (((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[n]) ≫ doubleCylinderToEdgeJoin n) ≫
    (simplicialJoinStdIso n 1).hom
  let b := (cylinderToSuffixPointJoin n ≫ simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.δ j.rev)) ≫
    (simplicialJoinStdIso n 1).hom
  have ha0 : leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫ a = leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫ b := by
    dsimp only [a, b]; rw [← Category.assoc, h0, Category.assoc]
  have ha1 : leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫ a = leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫ b := by
    dsimp only [a, b]; rw [← Category.assoc, h1, Category.assoc]
  change a = b
  have hVtx (v : ((Δ[1] : SSet.{v}) ⊗ Δ[n]) _⦋0⦌) : a.app (op ⦋0⦌) v = b.app (op ⦋0⦌) v := by
    rcases v with ⟨t, x⟩
    have ht : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
      rcases Fin.eq_zero_or_eq_succ (t 0) with ht0 | ⟨k, hk⟩
      · left; apply stdSimplex.ext; intro i; fin_cases i; exact ht0
      · right; apply stdSimplex.ext; intro i; fin_cases i
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0; exact hk
    rcases ht with rfl | rfl
    · have hL0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2), x) =
          (leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫ a).app (op ⦋0⦌) x := rfl
      have hR0 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2), x) =
          (leftCylinderEndpoint 0 (Δ[n] : SSet.{v}) ≫ b).app (op ⦋0⦌) x := rfl
      rw [hL0, hR0, ha0]
    · have hL1 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2), x) =
          (leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫ a).app (op ⦋0⦌) x := rfl
      have hR1 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2), x) =
          (leftCylinderEndpoint 1 (Δ[n] : SSet.{v}) ≫ b).app (op ⦋0⦌) x := rfl
      rw [hL1, hR1, ha1]
  apply SSet.hom_ext; rintro ⟨⟨r⟩⟩; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.ext; intro i
  let c : ⦋0⦌ ⟶ ⦋r⦌ := SimplexCategory.const ⦋0⦌ ⦋r⦌ i
  have ha := ConcreteCategory.congr_hom (a.naturality c.op) z
  have hb := ConcreteCategory.congr_hom (b.naturality c.op) z
  have hEval (y : (Δ[n + 1 + 1] : SSet.{v}) _⦋r⦌) :
      ((Δ[n + 1 + 1] : SSet.{v}).map c.op y) 0 = y i := rfl
  rw [← hEval (a.app (op ⦋r⦌) z), ← hEval (b.app (op ⦋r⦌) z)]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at ha hb
  rw [← ha, ← hb, hVtx]

/-- If `b₀` is initial in a quasicategory `B`, then for every vertex `y` of `B`, the right mapping
space `rightMappingSpace b₀ y` is contractible (`HasSimplicialHomotopyInverse (terminal.from _)`). -/
private theorem hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial
    {B : SSet.{v}} [B.Quasicategory] {b₀ : B _⦋0⦌} (hInit : IsInitial B b₀) (y : B _⦋0⦌) :
    HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace b₀ y)) := by
  have : (⊤_ SSet.{v}).KanComplex := kanComplex_terminal_local
  have : (rightMappingSpace b₀ y).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (SSet.const y) (SSet.const b₀)
  have : (LeanFormalizations.Quasicategories.rightMappingSpace b₀ y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex b₀ y
  have : (leftMappingSpace b₀ y).KanComplex := leftMappingSpace_kanComplex b₀ y
  have : (simplicialUndercategoryFiber (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)
      (SSet.const y)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B) (SSet.const y)
  have hTrivB : trivialKanFibrations (simplicialUndercategoryProjection
      (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)) :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection b₀).1 hInit
  have hLeftContr : HasSimplicialHomotopyInverse
      (terminal.from (simplicialUndercategoryFiber (SSet.const b₀) (SSet.const y))) :=
    hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations hTrivB (SSet.const y)
  have hIsoL : simplicialUndercategoryFiber (SSet.const b₀) (SSet.const y) ≅ leftMappingSpace b₀ y :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace b₀ y
  have hTermL : HasSimplicialHomotopyInverse (terminal.from (leftMappingSpace b₀ y)) := by
    rw [show terminal.from (leftMappingSpace b₀ y) = hIsoL.inv ≫ terminal.from _ from
      terminalIsTerminal.hom_ext _ _]
    exact hasSimplicialHomotopyInverse_comp_local
      (hasSimplicialHomotopyInverse_of_isIso_local hIsoL.inv) hLeftContr
  have hIsoRL := rightLeftMappingIso b₀ y
  have hTermR' : IsIso (KanHomotopyCategory.classOf
      (X := rightMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩)
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace b₀ y))) := by
    have hEqT : KanHomotopyCategory.classOf
        (X := rightMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩)
        (terminal.from _) =
        hIsoRL.hom ≫ KanHomotopyCategory.classOf
          (X := leftMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) (terminal.from _) := by
      obtain ⟨r, hr⟩ := Quot.mk_surjective hIsoRL.hom
      rw [← hr]
      change KanHomotopyCategory.classOf
          (X := rightMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) (terminal.from _) =
        KanHomotopyCategory.classOf
          (X := rightMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) (r ≫ terminal.from _)
      rw [terminalIsTerminal.hom_ext (r ≫ terminal.from _) (terminal.from _)]
    rw [hEqT]
    have : IsIso (KanHomotopyCategory.classOf
        (X := leftMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) (terminal.from _)) :=
      (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := leftMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) _).2 hTermL
    infer_instance
  have hR : HasSimplicialHomotopyInverse
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace b₀ y)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := rightMappingKan b₀ y) (Y := ⟨⊤_ SSet.{v}, inferInstance⟩) _).1 hTermR'
  rw [show terminal.from (rightMappingSpace b₀ y) =
      (rightMappingSpaceIso b₀ y).hom ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
  exact hasSimplicialHomotopyInverse_comp_local
    (hasSimplicialHomotopyInverse_of_isIso_local (rightMappingSpaceIso b₀ y).hom) hR

/-- For a Cartesian fibration `π : E ⟶ B`, a vertex `t₀ ∈ E` whose image `b₀ = π(t₀)` is initial
in `B`, and a `π`-Cartesian edge `e : Δ¹ ⟶ E`, the restriction map `r₁ : E_{/e} ×_E {t₀} ⟶
E_{/e(1)} ×_E {t₀}` has a simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_of_isInitial
    {E B : SSet.{v}} [B.Quasicategory] {π : E ⟶ B} (hπ : IsCartesianFibration π)
    (t₀ : E _⦋0⦌) (hInit : IsInitial B (π.app (op ⦋0⦌) t₀))
    (e : (Δ[1] : SSet.{v}) ⟶ E) (he : IsCartesianEdge π e) :
    HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop e (SSet.const t₀)) := by
  have : InnerFibration π := hπ.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration π
  have hHC := (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare π e).1 he
    (SSet.const t₀)
  have : (⊤_ SSet.{v}).KanComplex := kanComplex_terminal_local
  have : (simplicialOvercategoryFiber e (SSet.const t₀)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber e (SSet.const t₀)
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e) (SSet.const t₀)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (simplicialOvercategoryFiber (e ≫ π) (SSet.const t₀ ≫ π)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e ≫ π) (SSet.const t₀ ≫ π)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : HomotopicalAlgebra.Fibration (cartesianEdgeFiberSquareRight π e (SSet.const t₀)) :=
    fibration_cartesianEdgeFiberSquareRight π e (SSet.const t₀)
  have hContr_pt (y : (Δ[0] : SSet.{v}) ⟶ B) :
      HasSimplicialHomotopyInverse (terminal.from (simplicialOvercategoryFiber y (SSet.const t₀ ≫ π))) := by
    have hEq_b : (SSet.const t₀ : (Δ[0] : SSet.{v}) ⟶ E) ≫ π = SSet.const (π.app (op ⦋0⦌) t₀) :=
      SSet.const_comp t₀ π
    have hEq_y : y = SSet.const (SSet.yonedaEquiv y) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hEqF : simplicialOvercategoryFiber y (SSet.const t₀ ≫ π) =
        rightMappingSpace (π.app (op ⦋0⦌) t₀) (SSet.yonedaEquiv y) := by
      change simplicialOvercategoryFiber y (SSet.const t₀ ≫ π) =
        simplicialOvercategoryFiber (SSet.const (SSet.yonedaEquiv y)) (SSet.const (π.app (op ⦋0⦌) t₀))
      rw [hEq_b, ← hEq_y]
    exact hEqF.symm ▸ hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial
      hInit (SSet.yonedaEquiv y)
  have hContr0 := hContr_pt (stdSimplex.δ (1 : Fin 2) ≫ e ≫ π)
  have hContr1 := hContr_pt (stdSimplex.δ (0 : Fin 2) ≫ e ≫ π)
  have hTrivBot : trivialKanFibrations (restrictionFiberSquareBottom (stdSimplex.δ (1 : Fin 2)) π e (SSet.const t₀)) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _
      leftAnodyneExtensions_initialEndpoint (e ≫ π) (SSet.const t₀ ≫ π)
  have hContrE : HasSimplicialHomotopyInverse
      (terminal.from (simplicialOvercategoryFiber (e ≫ π) (SSet.const t₀ ≫ π))) := by
    rw [show terminal.from (simplicialOvercategoryFiber (e ≫ π) (SSet.const t₀ ≫ π)) =
        restrictionFiberSquareBottom (stdSimplex.δ (1 : Fin 2)) π e (SSet.const t₀) ≫
          terminal.from _ from terminalIsTerminal.hom_ext _ _]
    have : (simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e ≫ π) (SSet.const t₀ ≫ π)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    exact hasSimplicialHomotopyInverse_comp_local
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivBot)) hContr0
  have hBotInv : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareBottom π e (SSet.const t₀)) := by
    have hComp : cartesianEdgeFiberSquareBottom π e (SSet.const t₀) ≫ terminal.from _ =
        terminal.from _ := terminalIsTerminal.hom_ext _ _
    exact hasSimplicialHomotopyInverse_of_comp_right_local hContr1 (hComp.symm ▸ hContrE)
  have hGap : HasSimplicialHomotopyInverse
      (pullback.lift (cartesianEdgeFiberSquareTop e (SSet.const t₀))
        (cartesianEdgeFiberSquareLeft π e (SSet.const t₀))
        (cartesianEdgeFiberSquare_commSq π e (SSet.const t₀)).w) :=
    (isHomotopyCartesian_iff_of_fibration (cartesianEdgeFiberSquare_commSq π e (SSet.const t₀))).1 hHC
  have hFst : HasSimplicialHomotopyInverse
      (pullback.fst (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
        (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))) := by
    have hPb := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := cartesianEdgeFiberSquareRight π e (SSet.const t₀))
      (t := cartesianEdgeFiberSquareBottom π e (SSet.const t₀))
      (p' := cartesianEdgeFiberSquareRight π e (SSet.const t₀))
      (t' := 𝟙 _)
      (cartesianEdgeFiberSquareBottom π e (SSet.const t₀)) (𝟙 _) (𝟙 _)
      (by simp) (by simp)
      hBotInv (hasSimplicialHomotopyInverse_of_isIso_local _)
      (hasSimplicialHomotopyInverse_of_isIso_local _)
    let hIsoId : pullback (cartesianEdgeFiberSquareRight π e (SSet.const t₀)) (𝟙 _) ≅
        simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e) (SSet.const t₀) :=
      asIso (pullback.fst _ (𝟙 _))
    have hEq : pullback.fst (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
        (cartesianEdgeFiberSquareBottom π e (SSet.const t₀)) =
        pullback.map (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
          (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))
          (cartesianEdgeFiberSquareRight π e (SSet.const t₀)) (𝟙 _)
          (𝟙 _) (cartesianEdgeFiberSquareBottom π e (SSet.const t₀)) (𝟙 _)
          (by simp) (by simp) ≫ hIsoId.hom := by
      change pullback.fst _ _ = pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.comp_id]
    rw [hEq]
    have : HomotopicalAlgebra.Fibration (pullback.snd (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
        (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))) :=
      kanFibration_pullback_snd _ _
    have : HomotopicalAlgebra.Fibration (pullback.snd (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
        (𝟙 _)) :=
      kanFibration_pullback_snd _ _
    have : (pullback (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
        (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))).KanComplex :=
      HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd _ _)
    have : (pullback (cartesianEdgeFiberSquareRight π e (SSet.const t₀)) (𝟙 _)).KanComplex :=
      HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd _ _)
    exact hasSimplicialHomotopyInverse_comp_local hPb
      (hasSimplicialHomotopyInverse_of_isIso_local hIsoId.hom)
  rw [show cartesianEdgeFiberSquareTop e (SSet.const t₀) =
      pullback.lift (cartesianEdgeFiberSquareTop e (SSet.const t₀))
        (cartesianEdgeFiberSquareLeft π e (SSet.const t₀))
        (cartesianEdgeFiberSquare_commSq π e (SSet.const t₀)).w ≫
        pullback.fst (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
          (cartesianEdgeFiberSquareBottom π e (SSet.const t₀)) from (pullback.lift_fst _ _ _).symm]
  have : HomotopicalAlgebra.Fibration (pullback.snd (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
      (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))) :=
    kanFibration_pullback_snd _ _
  have : (pullback (cartesianEdgeFiberSquareRight π e (SSet.const t₀))
      (cartesianEdgeFiberSquareBottom π e (SSet.const t₀))).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd _ _)
  exact hasSimplicialHomotopyInverse_comp_local hGap hFst

private def cylinderMappingFiberIsoPullback {E S : SSet.{v}} (t₀ : E _⦋0⦌) (r : S ⟶ E)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (ej : E _⦋0⦌) (hsr : s ≫ r = SSet.const ej) :
    cylinderMappingFiber t₀ ej ≅ pullback (pullback.snd (fixedSourceArrowsTarget t₀) r) s where
  hom := pullback.lift
    (pullback.lift
      ((fixedSourceArrowsHomEquiv t₀).symm
        ⟨(cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val,
          (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.1⟩)
      (stdSimplex.isTerminalObj₀.from _ ≫ s) (by
        rw [Category.assoc, hsr, SSet.comp_const, ← fixedSourceArrowsHomEquiv_target,
          Equiv.apply_symm_apply]
        exact (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.2))
    (stdSimplex.isTerminalObj₀.from _) (by rw [pullback.lift_snd])
  inv := (cylinderMappingFiberHomEquiv t₀ ej).symm
    ⟨(fixedSourceArrowsHomEquiv t₀ (pullback.fst _ s ≫ pullback.fst _ r)).val,
      (fixedSourceArrowsHomEquiv t₀ _).property, by
        rw [fixedSourceArrowsHomEquiv_target, Category.assoc, pullback.condition,
          ← Category.assoc, pullback.condition, Category.assoc, hsr, SSet.comp_const]⟩
  hom_inv_id := by
    apply (cylinderMappingFiberHomEquiv t₀ ej).injective; apply Subtype.ext
    rw [cylinderMappingFiberHomEquiv_naturality]
    let fH : cylinderMappingFiber t₀ ej ⟶ pullback (pullback.snd (fixedSourceArrowsTarget t₀) r) s :=
      pullback.lift
        (pullback.lift
          ((fixedSourceArrowsHomEquiv t₀).symm
            ⟨(cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val,
              (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.1⟩)
          (stdSimplex.isTerminalObj₀.from _ ≫ s) (by
            rw [Category.assoc, hsr, SSet.comp_const, ← fixedSourceArrowsHomEquiv_target,
              Equiv.apply_symm_apply]
            exact (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.2))
        (stdSimplex.isTerminalObj₀.from _) (by rw [pullback.lift_snd])
    have hF : fH ≫ pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r) s ≫
        pullback.fst (fixedSourceArrowsTarget t₀) r =
        (fixedSourceArrowsHomEquiv t₀).symm
          ⟨(cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val,
            (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.1⟩ := by
      dsimp only [fH]; rw [pullback.lift_fst_assoc, pullback.lift_fst]
    have hInvVal : (cylinderMappingFiberHomEquiv t₀ ej
        ((cylinderMappingFiberHomEquiv t₀ ej).symm
          ⟨(fixedSourceArrowsHomEquiv t₀ (pullback.fst _ s ≫ pullback.fst _ r)).val,
            (fixedSourceArrowsHomEquiv t₀ _).property, by
              rw [fixedSourceArrowsHomEquiv_target, Category.assoc, pullback.condition,
                ← Category.assoc, pullback.condition, Category.assoc, hsr, SSet.comp_const]⟩)).val =
        (fixedSourceArrowsHomEquiv t₀ (pullback.fst _ s ≫ pullback.fst _ r)).val := by
      rw [Equiv.apply_symm_apply]
    change ((Δ[1] : SSet.{v}) ◁ fH) ≫ _ = (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val
    rw [hInvVal]
    exact (fixedSourceArrowsHomEquiv_naturality t₀ fH (pullback.fst _ s ≫ pullback.fst _ r)).symm.trans
      ((congrArg (fun m ↦ (fixedSourceArrowsHomEquiv t₀ m).val) hF).trans
        (by rw [Equiv.apply_symm_apply]))
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
        apply (fixedSourceArrowsHomEquiv t₀).injective; apply Subtype.ext
        rw [fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply,
          ← cylinderMappingFiberHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]
      · conv_rhs => rw [Category.id_comp, pullback.condition]
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd, ← Category.assoc]
        congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem cylinderMappingFiberIsoPullback_hom_fst {E S : SSet.{v}} (t₀ : E _⦋0⦌) (r : S ⟶ E)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (ej : E _⦋0⦌) (hsr : s ≫ r = SSet.const ej) :
    (cylinderMappingFiberIsoPullback t₀ r s ej hsr).hom ≫
        pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r) s ≫
        pullback.fst (fixedSourceArrowsTarget t₀) r =
      (fixedSourceArrowsHomEquiv t₀).symm
        ⟨(cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val,
          (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.1⟩ := by
  dsimp only [cylinderMappingFiberIsoPullback]
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

set_option maxHeartbeats 400000 in
/-- **Link 4 (Cartesian cylinder transport on `fixedSourceArrowsTarget t₀`).**
Given a Cartesian fibration `π : E ⟶ B`, a vertex `t₀ ∈ E` lying over an initial vertex of `B`,
and a cylinder `R : Δ¹ ⊗ S ⟶ E` whose fiber edges are `π`-Cartesian, the pullbacks of
`fixedSourceArrowsTarget t₀` along the `0`- and `1`-endpoints of `R` are covariantly equivalent
over `S`. -/
theorem leftFibrationCovariantZigzag_fixedSource_of_cartesianCylinder
    {E B S : SSet.{v}} [B.Quasicategory] {π : E ⟶ B} (hπ : IsCartesianFibration π)
    (t₀ : E _⦋0⦌) (hInit : IsInitial B (π.app (op ⦋0⦌) t₀))
    (R : (Δ[1] : SSet.{v}) ⊗ S ⟶ E)
    (hR_cart : ∀ s : S _⦋0⦌,
      IsCartesianEdge π (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const s) ≫ R)) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (fixedSourceArrowsTarget t₀) (leftCylinderEndpoint 0 S ≫ R)))
      (Over.mk (pullback.snd (fixedSourceArrowsTarget t₀) (leftCylinderEndpoint 1 S ≫ R))) := by
  have : InnerFibration π := hπ.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration π
  have hLF : leftFibrations (fixedSourceArrowsTarget t₀) := leftFibrations_fixedSourceArrowsTarget t₀
  let P_R := pullback (fixedSourceArrowsTarget t₀) R
  have hLF_R : leftFibrations (pullback.snd (fixedSourceArrowsTarget t₀) R) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ R) hLF
  let r₀ := leftCylinderEndpoint 0 S ≫ R
  let r₁ := leftCylinderEndpoint 1 S ≫ R
  let P₀ := pullback (fixedSourceArrowsTarget t₀) r₀
  let P₁ := pullback (fixedSourceArrowsTarget t₀) r₁
  have hLF₀ : leftFibrations (pullback.snd (fixedSourceArrowsTarget t₀) r₀) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ r₀) hLF
  have hLF₁ : leftFibrations (pullback.snd (fixedSourceArrowsTarget t₀) r₁) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ r₁) hLF
  -- Lift `Δ¹ ⊗ P₀ ⟶ P_R` over `Δ¹ ⊗ S` using left-anodyne `leftCylinderEndpoint 0 P₀`!
  let ι₀ : P₀ ⟶ P_R := pullback.lift (pullback.fst _ r₀) (pullback.snd _ r₀ ≫ leftCylinderEndpoint 0 S)
    (by rw [Category.assoc, pullback.condition])
  have hLA₀ : leftAnodyneExtensions (leftCylinderEndpoint 0 P₀) := by
    have hEq : leftCylinderEndpoint 0 P₀ =
        lift (stdSimplex.isTerminalObj₀.from P₀) (𝟙 P₀) ≫ (stdSimplex.δ (1 : Fin 2) ▷ P₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      · simp [leftCylinderEndpoint]
    rw [hEq]
    have : IsIso (lift (stdSimplex.isTerminalObj₀.from P₀) (𝟙 P₀)) := isIso_lift_point_id_local P₀
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
      (leftAnodyneExtensions_whiskerRight_local P₀ leftAnodyneExtensions_initialEndpoint)
  have sq : CommSq ι₀ (leftCylinderEndpoint 0 P₀) (pullback.snd (fixedSourceArrowsTarget t₀) R)
      ((Δ[1] : SSet.{v}) ◁ pullback.snd (fixedSourceArrowsTarget t₀) r₀) := ⟨by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀, leftCylinderEndpoint, SSet.comp_const]⟩
  obtain ⟨L⟩ := ((hLA₀ _ hLF_R).sq_hasLift sq).exists_lift
  let L_R : (Δ[1] : SSet.{v}) ⊗ P₀ ⟶ P_R := L.l
  -- Restrict `L_R` to `t = 1` to get `θ : P₀ ⟶ P₁` over `S`!
  let θ_left : P₀ ⟶ P₁ :=
    pullback.lift (leftCylinderEndpoint 1 P₀ ≫ L_R ≫ pullback.fst _ R)
      (pullback.snd _ r₀) (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc L_R,
          L.fac_right, ← Category.assoc]
        have hEq : leftCylinderEndpoint 1 P₀ ≫ ((Δ[1] : SSet.{v}) ◁ pullback.snd _ r₀) =
            pullback.snd _ r₀ ≫ leftCylinderEndpoint 1 S := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
        rw [hEq, Category.assoc])
  let θ : Over.mk (pullback.snd (fixedSourceArrowsTarget t₀) r₀) ⟶
      Over.mk (pullback.snd (fixedSourceArrowsTarget t₀) r₁) :=
    Over.homMk θ_left (pullback.lift_snd _ _ _)
  refine LeftFibrationCovariantZigzag.of_vertexFibres θ hLF₀ hLF₁ fun s ↦ ?_
  -- Over a vertex `s : Δ[0] ⟶ S`, let `e := lift (𝟙 Δ[1]) (const (yonedaEquiv s)) ≫ R : Δ[1] ⟶ E`!
  let s₀ := SSet.yonedaEquiv s
  have hsEq : s = SSet.const s₀ := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let e : (Δ[1] : SSet.{v}) ⟶ E := lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const s₀) ≫ R
  have he : IsCartesianEdge π e := hR_cart s₀
  let e₀ : E _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
  let e₁ : E _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)
  have he₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const e₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have he₁ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const e₁ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hs_r₀ : s ≫ r₀ = SSet.const e₀ := by
    rw [← he₀, hsEq]
    dsimp only [e, r₀, leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id,
        stdSimplex.δ_one_eq_const]
    · simp [SSet.comp_const]
  have hs_r₁ : s ≫ r₁ = SSet.const e₁ := by
    rw [← he₁, hsEq]
    dsimp only [e, r₁, leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id,
        stdSimplex.δ_zero_eq_const]
    · simp [SSet.comp_const]
  -- Let `C_e := pullback (fixedSourceArrowsTarget t₀) e` over `Δ[1]`!
  let C_e := pullback (fixedSourceArrowsTarget t₀) e
  have hLF_e : leftFibrations (pullback.snd (fixedSourceArrowsTarget t₀) e) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ e) hLF
  have hSmooth_e : smoothMaps (pullback.snd (fixedSourceArrowsTarget t₀) e) :=
    (isSmooth_iff_smoothMaps _).1
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hLF_e))
  -- Build the strict map `κ : Δ[1] ⊗ (E_{/e} ×_E {t₀}) ⟶ C_e` over `Δ[1]` using `doubleCylinderToEdgeJoin`!
  let W := simplicialOvercategoryFiber e (SSet.const t₀)
  let κ_map : (Δ[1] : SSet.{v}) ⊗ W ⟶ C_e :=
    pullback.lift
      ((fixedSourceArrowsHomEquiv t₀).symm
        ⟨{ app := fun ⟨⟨k⟩⟩ ↦ ↾fun z ↦
            let wMap : (Δ[k] : SSet.{v}) ⟶ W := SSet.yonedaEquiv.symm z.2.2
            let jMap := (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k] wMap).val
            (doubleCylinderToEdgeJoin k ≫ jMap).app (op ⦋k⦌)
              (z.1, (z.2.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))))
           naturality := fun ⟨⟨m⟩⟩ ⟨⟨k⟩⟩ ⟨φ⟩ ↦ by
             apply ConcreteCategory.hom_ext; intro z
             rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
             let wMap : (Δ[m] : SSet.{v}) ⟶ W := SSet.yonedaEquiv.symm z.2.2
             have hNat := simplicialOvercategoryFiberHomEquiv_naturality e (SSet.const t₀) (stdSimplex.map φ) wMap
             have hW : SSet.yonedaEquiv.symm (W.map φ.op z.2.2) = stdSimplex.map φ ≫ wMap :=
               (yonedaEquiv_symm_map_local φ z.2.2).symm
             change (doubleCylinderToEdgeJoin k ≫
                 (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k]
                   (SSet.yonedaEquiv.symm (W.map φ.op z.2.2))).val).app (op ⦋k⦌)
                 (((Δ[1] : SSet.{v}).map φ.op z.1), (((Δ[1] : SSet.{v}).map φ.op z.2.1),
                   SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v})))) = _
             rw [hW, hNat, ← Category.assoc, ← doubleCylinderToEdgeJoin_naturality φ, Category.assoc]
             let jMapM := (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[m] wMap).val
             let pt : ((Δ[1] : SSet.{v}) ⊗ ((Δ[1] : SSet.{v}) ⊗ Δ[m])).obj (op ⦋m⦌) :=
               (z.1, (z.2.1, SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{v}))))
             have hNatM := ConcreteCategory.congr_hom ((doubleCylinderToEdgeJoin m ≫ jMapM).naturality φ.op) pt
             rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNatM
             exact hNatM },
         by
           apply SSet.hom_ext; rintro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro z
           let wMap : (Δ[k] : SSet.{v}) ⟶ W := SSet.yonedaEquiv.symm z.2
           let jMap := (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k] wMap)
           have h0 : (leftCylinderEndpoint 0 ((Δ[1] : SSet.{v}) ⊗ Δ[k]) ≫
               doubleCylinderToEdgeJoin k ≫ jMap.val).app (op ⦋k⦌)
               (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) =
               (snd (Δ[1] : SSet.{v}) Δ[k] ≫ simplicialJoinInl Δ[k] Δ[1] ≫ jMap.val).app (op ⦋k⦌)
               (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) := by
             rw [← Category.assoc, doubleCylinderToEdgeJoin_zero k, Category.assoc]
           change (leftCylinderEndpoint 0 ((Δ[1] : SSet.{v}) ⊗ Δ[k]) ≫
               doubleCylinderToEdgeJoin k ≫ jMap.val).app (op ⦋k⦌)
               (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) = _
           have hInl : (snd (Δ[1] : SSet.{v}) Δ[k] ≫ simplicialJoinInl Δ[k] Δ[1] ≫ jMap.val).app (op ⦋k⦌)
               (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) =
               (SSet.const t₀ : (Δ[1] : SSet.{v}) ⊗ W ⟶ E).app (op ⦋k⦌) z := by
             rw [jMap.property.1]; rfl
           exact h0.trans hInl⟩)
      (fst (Δ[1] : SSet.{v}) W)
      (by
        rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply]
        apply SSet.hom_ext; rintro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro z
        let wMap : (Δ[k] : SSet.{v}) ⟶ W := SSet.yonedaEquiv.symm z.2
        let jMap := (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k] wMap)
        have h1 : (leftCylinderEndpoint 1 ((Δ[1] : SSet.{v}) ⊗ Δ[k]) ≫
            doubleCylinderToEdgeJoin k ≫ jMap.val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) =
            (fst (Δ[1] : SSet.{v}) Δ[k] ≫ simplicialJoinInr Δ[k] Δ[1] ≫ jMap.val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) := by
          rw [← Category.assoc, doubleCylinderToEdgeJoin_one k, Category.assoc]
        change (leftCylinderEndpoint 1 ((Δ[1] : SSet.{v}) ⊗ Δ[k]) ≫
            doubleCylinderToEdgeJoin k ≫ jMap.val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) = _
        have hInr : (fst (Δ[1] : SSet.{v}) Δ[k] ≫ simplicialJoinInr Δ[k] Δ[1] ≫ jMap.val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) = (fst _ W ≫ e).app (op ⦋k⦌) z := by
          rw [jMap.property.2]; rfl
        exact h1.trans hInr)
  -- Define `inc₀ : P₀_s ⟶ C_e` and `inc₁ : P₁_s ⟶ C_e`, and show `inc₁` is right anodyne!
  let inc₀ : pullback (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s ⟶ C_e :=
    pullback.lift (pullback.fst _ s ≫ pullback.fst _ r₀)
      (pullback.snd _ s ≫ stdSimplex.δ (1 : Fin 2)) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, hs_r₀, ← he₀, Category.assoc])
  let inc₁ : pullback (pullback.snd (fixedSourceArrowsTarget t₀) r₁) s ⟶ C_e :=
    pullback.lift (pullback.fst _ s ≫ pullback.fst _ r₁)
      (pullback.snd _ s ≫ stdSimplex.δ (0 : Fin 2)) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, hs_r₁, ← he₁, Category.assoc])
  have hPb1 : IsPullback inc₁ (pullback.snd (pullback.snd (fixedSourceArrowsTarget t₀) r₁) s)
      (pullback.snd (fixedSourceArrowsTarget t₀) e) (stdSimplex.δ (0 : Fin 2)) := by
    refine ⟨⟨pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift
        (pullback.lift (c.fst ≫ pullback.fst _ e) (c.snd ≫ s) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, c.condition,
            Category.assoc, he₁, ← hs_r₁, Category.assoc]))
        c.snd (pullback.lift_snd _ _ _))
      (fun c ↦ by
        apply pullback.hom_ext
        · simp [inc₁, Category.assoc]
        · simp [inc₁, Category.assoc, c.condition])
      (fun c ↦ pullback.lift_snd _ _ _)
      (fun c m h1' h2' ↦ by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simpa [inc₁, Category.assoc] using congrArg (· ≫ pullback.fst _ e) h1'
          · rw [pullback.lift_fst, pullback.lift_snd, Category.assoc, pullback.condition,
              ← Category.assoc, h2']
        · exact h2'.trans (pullback.lift_snd _ _ _).symm)⟩⟩
  have hInc₁_geom : simplicialGeometricWeakEquivalences inc₁ :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_of_isPullback_smoothMaps hPb1 hSmooth_e
          rightAnodyneExtensions_terminalEndpoint))
  -- Build the `Δ[1]`-homotopy in `C_e` from `inc₀` to `θ_s ≫ inc₁` via `L_R`!
  let H_s : (Δ[1] : SSet.{v}) ⊗ pullback (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s ⟶ C_e :=
    pullback.lift
      (((Δ[1] : SSet.{v}) ◁ pullback.fst _ s) ≫ L_R ≫ pullback.fst _ R)
      (fst (Δ[1] : SSet.{v}) _) (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc L_R,
          L.fac_right, ← Category.assoc]
        dsimp only [e]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, whiskerLeft_fst, Category.assoc, lift_fst,
            Category.comp_id]
        · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
            pullback.condition, hsEq, SSet.comp_const, SSet.comp_const, Category.assoc, lift_snd,
            SSet.comp_const])
  have hHs0 : leftCylinderEndpoint 0 _ ≫ H_s = inc₀ := by
    apply pullback.hom_ext
    · simp only [H_s, inc₀, Category.assoc, pullback.lift_fst]
      have hL0 : leftCylinderEndpoint 0 _ ≫ ((Δ[1] : SSet.{v}) ◁
            pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s) =
          pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s ≫ leftCylinderEndpoint 0 P₀ := by
        dsimp only [leftCylinderEndpoint]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst, SSet.comp_const]
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp,
            Category.assoc, lift_snd, Category.comp_id]
      rw [← Category.assoc, hL0, Category.assoc, ← Category.assoc (leftCylinderEndpoint 0 P₀),
        L.fac_left, pullback.lift_fst]
    · simp only [H_s, inc₀, Category.assoc, pullback.lift_snd, leftCylinderEndpoint, lift_fst,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hHs1 : leftCylinderEndpoint 1 _ ≫ H_s = ((Over.pullback s).map θ).left ≫ inc₁ := by
    have hPbFst : ((Over.pullback s).map θ).left ≫
        pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₁) s =
        pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s ≫ θ_left :=
      pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · simp only [H_s, inc₁, Category.assoc, pullback.lift_fst]
      have hL1 : leftCylinderEndpoint 1 _ ≫ ((Δ[1] : SSet.{v}) ◁
            pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s) =
          pullback.fst (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s ≫ leftCylinderEndpoint 1 P₀ := by
        dsimp only [leftCylinderEndpoint]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst, SSet.comp_const]
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp,
            Category.assoc, lift_snd, Category.comp_id]
      rw [← Category.assoc, hL1, Category.assoc, ← Category.assoc (((Over.pullback s).map θ).left),
        hPbFst, Category.assoc, show θ_left ≫ pullback.fst (fixedSourceArrowsTarget t₀) r₁ =
          leftCylinderEndpoint 1 P₀ ≫ L_R ≫ pullback.fst (fixedSourceArrowsTarget t₀) R from
          pullback.lift_fst _ _ _]
    · simp only [H_s, inc₁, Category.assoc, pullback.lift_snd, leftCylinderEndpoint, lift_fst,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
  -- Identify the `0`- and `1`-endpoints of `κ_map` with `r₀ ≫ rightToCyl₀ ≫ inc₀` and `r₁ ≫ rightToCyl₁ ≫ inc₁`!
  let cylIso₀ := cylinderMappingFiberIsoPullback t₀ r₀ s e₀ hs_r₀
  let cylIso₁ := cylinderMappingFiberIsoPullback t₀ r₁ s e₁ hs_r₁
  let g₀ : W ⟶ pullback (pullback.snd (fixedSourceArrowsTarget t₀) r₀) s :=
    restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) e (SSet.const t₀) ≫
      (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) he₀)).hom ≫
      (rightMappingSpaceIso t₀ e₀).hom ≫ rightMappingSpaceToCylinderFiber t₀ e₀ ≫ cylIso₀.hom
  let g₁ : W ⟶ pullback (pullback.snd (fixedSourceArrowsTarget t₀) r₁) s :=
    cartesianEdgeFiberSquareTop e (SSet.const t₀) ≫
      (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) he₁)).hom ≫
      (rightMappingSpaceIso t₀ e₁).hom ≫ rightMappingSpaceToCylinderFiber t₀ e₁ ≫ cylIso₁.hom
  have hκ_end (j : Fin 2) (ej : E _⦋0⦌) (hej : stdSimplex.δ j.rev ≫ e = SSet.const ej)
      (rj : S ⟶ E) (hs_rj : s ≫ rj = SSet.const ej)
      (cylIsoJ : cylinderMappingFiber t₀ ej ≅ pullback (pullback.snd (fixedSourceArrowsTarget t₀) rj) s)
      (hCylFst : cylIsoJ.hom ≫ pullback.fst _ s ≫ pullback.fst _ rj =
        (fixedSourceArrowsHomEquiv t₀).symm
          ⟨(cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val,
            (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).property.1⟩)
      (incJ : pullback (pullback.snd (fixedSourceArrowsTarget t₀) rj) s ⟶ C_e)
      (hIncFst : incJ ≫ pullback.fst _ e = pullback.fst _ s ≫ pullback.fst _ rj)
      (hIncSnd : incJ ≫ pullback.snd _ e = pullback.snd _ s ≫ stdSimplex.δ j.rev) :
      leftCylinderEndpoint j W ≫ κ_map =
        (simplicialOvercategoryFiberRestrict (p := e) (stdSimplex.δ j.rev) rfl (SSet.const t₀) ≫
          (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) hej)).hom ≫
          (rightMappingSpaceIso t₀ ej).hom ≫ rightMappingSpaceToCylinderFiber t₀ ej ≫
          cylIsoJ.hom) ≫ incJ := by
    apply pullback.hom_ext
    · apply (fixedSourceArrowsHomEquiv t₀).injective; apply Subtype.ext
      apply SSet.hom_ext; rintro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro z
      let wMap : (Δ[k] : SSet.{v}) ⟶ W := SSet.yonedaEquiv.symm z.2
      have hLHS : ((fixedSourceArrowsHomEquiv t₀
          ((leftCylinderEndpoint j W ≫ κ_map) ≫ pullback.fst _ e)).val).app (op ⦋k⦌) z =
          (((Δ[1] : SSet.{v}) ◁ leftCylinderEndpoint j Δ[k]) ≫ doubleCylinderToEdgeJoin k ≫
            (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k] wMap).val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) := by
        rw [Category.assoc, pullback.lift_fst, fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      rw [hLHS, ← Category.assoc, doubleCylinderToEdgeJoin_endpoint k j, Category.assoc]
      let fR : (Δ[k] : SSet.{v}) ⟶ rightMappingSpace t₀ ej :=
        wMap ≫ simplicialOvercategoryFiberRestrict (p := e) (stdSimplex.δ j.rev) rfl (SSet.const t₀) ≫
          (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) hej)).hom
      have hfR_val : (rightMappingSpaceHomEquiv Δ[k] t₀ ej fR).val =
          simplicialJoinBifunctor.map (𝟙 Δ[k] ×ₘ stdSimplex.δ j.rev) ≫
            (simplicialOvercategoryFiberHomEquiv e (SSet.const t₀) Δ[k] wMap).val := by
        have hCast : ∀ {q₁ q₂ : (Δ[0] : SSet.{v}) ⟶ E} (hq : q₁ = q₂)
            (g : (Δ[k] : SSet.{v}) ⟶ simplicialOvercategoryFiber q₁ (SSet.const t₀)),
            (simplicialOvercategoryFiberHomEquiv q₂ (SSet.const t₀) Δ[k]
              (g ≫ (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) hq)).hom)).val =
              (simplicialOvercategoryFiberHomEquiv q₁ (SSet.const t₀) Δ[k] g).val := by
          rintro _ _ rfl _; simp
        dsimp only [fR]
        rw [rightMappingSpaceHomEquiv_val, ← Category.assoc, hCast hej,
          simplicialOvercategoryFiberHomEquiv_restrict]
      have hComp := rightMappingSpaceToCylinderFiber_computation t₀ ej
        (fR ≫ (rightMappingSpaceIso t₀ ej).hom)
      rw [rightMappingSpaceIso_probe, hfR_val] at hComp
      let mJ : W ⟶ cylinderMappingFiber t₀ ej :=
        simplicialOvercategoryFiberRestrict (p := e) (stdSimplex.δ j.rev) rfl (SSet.const t₀) ≫
          (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) hej)).hom ≫
          (rightMappingSpaceIso t₀ ej).hom ≫ rightMappingSpaceToCylinderFiber t₀ ej
      have hRHS_val : (fixedSourceArrowsHomEquiv t₀
          (((mJ ≫ cylIsoJ.hom) ≫ incJ) ≫ pullback.fst _ e)).val =
          ((Δ[1] : SSet.{v}) ◁ mJ) ≫ (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val := by
        rw [Category.assoc _ incJ, hIncFst, Category.assoc, hCylFst,
          fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply]
      change _ = ((fixedSourceArrowsHomEquiv t₀ (((mJ ≫ cylIsoJ.hom) ≫ incJ) ≫ pullback.fst _ e)).val).app (op ⦋k⦌) z
      rw [hRHS_val]
      have hApp : (((Δ[1] : SSet.{v}) ◁ wMap) ≫
          ((Δ[1] : SSet.{v}) ◁ mJ) ≫
            (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val) =
          (cylinderMappingFiberHomEquiv t₀ ej
            ((fR ≫ (rightMappingSpaceIso t₀ ej).hom) ≫ rightMappingSpaceToCylinderFiber t₀ ej)).val := by
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← cylinderMappingFiberHomEquiv_naturality,
          Category.comp_id]
        simp only [fR, mJ, Category.assoc]
      have hZ : z = ((Δ[1] : SSet.{v}) ◁ wMap).app (op ⦋k⦌)
          (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) := by
        apply Prod.ext; · rfl
        · change z.2 = wMap.app (op ⦋k⦌) (SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v})))
          have h := SSet.yonedaEquiv_comp (𝟙 (Δ[k] : SSet.{v})) wMap
          rw [Category.id_comp] at h
          exact (Equiv.apply_symm_apply SSet.yonedaEquiv z.2).symm.trans h
      have hEval : (((Δ[1] : SSet.{v}) ◁ mJ) ≫
          (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val).app (op ⦋k⦌) z =
          (((Δ[1] : SSet.{v}) ◁ wMap) ≫ ((Δ[1] : SSet.{v}) ◁ mJ) ≫
            (cylinderMappingFiberHomEquiv t₀ ej (𝟙 _)).val).app (op ⦋k⦌)
            (z.1, SSet.yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) := by
        conv_lhs => rw [hZ]
        rfl
      rw [hEval, hApp, hComp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hIncSnd]
      dsimp only [leftCylinderEndpoint]
      rw [lift_fst]
      have hd : (stdSimplex.δ j.rev : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm j) := by
        fin_cases j
        · exact stdSimplex.δ_one_eq_const
        · exact stdSimplex.δ_zero_eq_const
      let prefixMap := (simplicialOvercategoryFiberRestrict (p := e) (stdSimplex.δ j.rev) rfl (SSet.const t₀) ≫
        (eqToIso (congrArg (simplicialOvercategoryFiber · (SSet.const t₀)) hej)).hom ≫
        (rightMappingSpaceIso t₀ ej).hom ≫ rightMappingSpaceToCylinderFiber t₀ ej ≫
        cylIsoJ.hom) ≫ pullback.snd (pullback.snd (fixedSourceArrowsTarget t₀) rj) s
      rw [← Category.assoc]
      exact ((congrArg (prefixMap ≫ ·) hd).trans (SSet.comp_const _ _)).symm
  have hκ0 : leftCylinderEndpoint 0 W ≫ κ_map = g₀ ≫ inc₀ :=
    hκ_end 0 e₀ he₀ r₀ hs_r₀ cylIso₀
      (cylinderMappingFiberIsoPullback_hom_fst t₀ r₀ s e₀ hs_r₀)
      inc₀ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hκ1 : leftCylinderEndpoint 1 W ≫ κ_map = g₁ ≫ inc₁ :=
    hκ_end 1 e₁ he₁ r₁ hs_r₁ cylIso₁
      (cylinderMappingFiberIsoPullback_hom_fst t₀ r₁ s e₁ hs_r₁)
      inc₁ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  -- Both `g₀` and `g₁` are geometric weak equivalences!
  have hg₀_geom : simplicialGeometricWeakEquivalences g₀ := by
    have hTriv0 : trivialKanFibrations (restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) e (SSet.const t₀)) :=
      trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _
        leftAnodyneExtensions_initialEndpoint e (SSet.const t₀)
    have h0 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv0))
    have h2 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t₀ e₀)
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h0
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
          (simplicialGeometricWeakEquivalences.comp_mem _ _ h2
            (simplicialGeometricWeakEquivalences.of_isIso _))))
  have hg₁_geom : simplicialGeometricWeakEquivalences g₁ := by
    have h1 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_of_isInitial hπ t₀ hInit e he)
    have h2 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t₀ e₁)
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
          (simplicialGeometricWeakEquivalences.comp_mem _ _ h2
            (simplicialGeometricWeakEquivalences.of_isIso _))))
  -- In `Q := toKanHomotopyCategory`, the two homotopies `κ_map` and `H_s` give
  -- `Q(g₀) ≫ Q(θ_s) ≫ Q(inc₁) = Q(g₀) ≫ Q(inc₀) = Q(g₁) ≫ Q(inc₁)`!
  let Q := toKanHomotopyCategory.{v}
  have hQ_end (A : SSet.{v}) : Q.map (leftCylinderEndpoint 0 A) = Q.map (leftCylinderEndpoint 1 A) := by
    have h0 : anodyneExtensions (leftCylinderEndpoint 0 A) :=
      leftAnodyneExtensions_le_anodyneExtensions _ (by
        have hEq : leftCylinderEndpoint 0 A =
            lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ (stdSimplex.δ (1 : Fin 2) ▷ A) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
          · simp [leftCylinderEndpoint]
        rw [hEq]
        have : IsIso (lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A)) := isIso_lift_point_id_local A
        exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
          (leftAnodyneExtensions_whiskerRight_local A leftAnodyneExtensions_initialEndpoint))
    have : IsIso (Q.map (leftCylinderEndpoint 0 A)) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions h0)
    have hComp : Q.map (leftCylinderEndpoint 0 A) ≫ Q.map (snd (Δ[1] : SSet.{v}) A) = 𝟙 _ := by
      rw [← Q.map_comp, leftCylinderEndpoint, lift_snd, Q.map_id]
    have hCompIso : IsIso (Q.map (leftCylinderEndpoint 0 A) ≫ Q.map (snd (Δ[1] : SSet.{v}) A)) := by
      rw [hComp]; exact inferInstance
    have : IsIso (Q.map (snd (Δ[1] : SSet.{v}) A)) :=
      IsIso.of_isIso_comp_left (Q.map (leftCylinderEndpoint 0 A)) _
    apply (cancel_mono (Q.map (snd (Δ[1] : SSet.{v}) A))).1
    rw [← Q.map_comp, ← Q.map_comp]
    simp only [leftCylinderEndpoint, lift_snd]
  have hEqQ : Q.map g₀ ≫ Q.map ((Over.pullback s).map θ).left ≫ Q.map inc₁ =
      Q.map g₁ ≫ Q.map inc₁ := by
    have hEq1 : Q.map (((Over.pullback s).map θ).left ≫ inc₁) = Q.map inc₀ := by
      rw [← hHs1, ← hHs0, Q.map_comp, Q.map_comp, hQ_end]
    have hEq2 : Q.map (g₀ ≫ inc₀) = Q.map (g₁ ≫ inc₁) := by
      rw [← hκ0, ← hκ1, Q.map_comp, Q.map_comp, hQ_end]
    rw [← Q.map_comp, hEq1, ← Q.map_comp, hEq2, Q.map_comp]
  have : IsIso (Q.map g₀) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hg₀_geom
  have : IsIso (Q.map g₁) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hg₁_geom
  have : IsIso (Q.map inc₁) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hInc₁_geom
  have hQθ_eq : Q.map ((Over.pullback s).map θ).left = inv (Q.map g₀) ≫ Q.map g₁ := by
    apply (cancel_mono (Q.map inc₁)).1
    apply (cancel_epi (Q.map g₀)).1
    simpa [Category.assoc] using hEqQ
  have hQθ : IsIso (Q.map ((Over.pullback s).map θ).left) := by rw [hQθ_eq]; infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hQθ

/-! ### Section 3: Fiber undercategory comparison over an initial base vertex -/

private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_fiber_of_isInitial
    {E B : SSet.{v}} [B.Quasicategory] {π : E ⟶ B} (hπ : IsCartesianFibration π)
    (b₀ : B _⦋0⦌) (hInit : IsInitial B b₀)
    (t₀ x : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)) t₀ x) := by
  let ι := pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)
  have : InnerFibration π := hπ.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration π
  have : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd π _)
  have hπt : π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) t₀) = b₀ := by
    have h := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := π) (g := SSet.const b₀)) (op ⦋0⦌)) t₀
    simpa [ι, SSet.const_app] using h
  have hπx : π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x) = b₀ := by
    have h := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := π) (g := SSet.const b₀)) (op ⦋0⦌)) x
    simpa [ι, SSet.const_app] using h
  let idB : (Δ[0] : SSet.{v}) ⟶ rightMappingSpace (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) t₀))
      (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x)) :=
    (rightMappingSpaceHomEquiv Δ[0] _ _).symm ⟨SSet.const b₀,
      by rw [SSet.comp_const, hπt], by rw [SSet.comp_const, hπx]⟩
  have hIdB_val : (rightMappingSpaceHomEquiv Δ[0] _ _ idB).val = SSet.const b₀ := by
    dsimp only [idB]; rw [Equiv.apply_symm_apply]
  have hPbMap : IsPullback
      (rightMappingSpaceMap ι t₀ x) (stdSimplex.isTerminalObj₀.from _)
      (rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)) idB := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · apply (rightMappingSpaceHomEquiv _ _ _).injective; apply Subtype.ext
      rw [rightMappingSpaceMap_homEquiv,
        show rightMappingSpaceMap ι t₀ x = 𝟙 _ ≫ rightMappingSpaceMap ι t₀ x from (Category.id_comp _).symm,
        rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality, hIdB_val, Category.assoc,
        show ι ≫ π = pullback.snd π (SSet.const b₀) ≫ SSet.const b₀ from pullback.condition,
        SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · intro c
      refine (rightMappingSpaceHomEquiv c.pt t₀ x).symm
        ⟨pullback.lift (rightMappingSpaceHomEquiv c.pt _ _ c.fst).val
          (stdSimplex.isTerminalObj₀.from _) ?_, ?_, ?_⟩
      · have hC := congrArg (fun m ↦ (rightMappingSpaceHomEquiv c.pt _ _ m).val) c.condition
        rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality, hIdB_val,
          SSet.comp_const] at hC
        exact hC.trans (SSet.comp_const _ _).symm
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, (rightMappingSpaceHomEquiv c.pt _ _ c.fst).property.1,
            SSet.const_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, (rightMappingSpaceHomEquiv c.pt _ _ c.fst).property.2,
            SSet.const_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro c
      apply (rightMappingSpaceHomEquiv c.pt _ _).injective; apply Subtype.ext
      rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply, pullback.lift_fst]
    · intro c; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro c m h1 _
      apply (rightMappingSpaceHomEquiv c.pt t₀ x).injective; apply Subtype.ext
      apply pullback.hom_ext
      · rw [Equiv.apply_symm_apply, pullback.lift_fst]
        have h := congrArg (fun f ↦ (rightMappingSpaceHomEquiv c.pt _ _ f).val) h1
        rwa [rightMappingSpaceMap_homEquiv] at h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (⊤_ SSet.{v}).KanComplex := kanComplex_terminal_local
  have : (rightMappingSpace (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (rightMappingSpace (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) t₀))
      (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x))).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : HomotopicalAlgebra.Fibration
      (rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)) :=
    fibration_rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)
  have hContrBase : HasSimplicialHomotopyInverse
      (terminal.from (rightMappingSpace (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) t₀))
        (π.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x)))) :=
    hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial (hπt.symm ▸ hInit) _
  have hIdB_inv : HasSimplicialHomotopyInverse idB := by
    have hTerm : idB ≫ terminal.from _ = terminal.from (Δ[0] : SSet.{v}) :=
      terminalIsTerminal.hom_ext _ _
    have : IsIso (terminal.from (Δ[0] : SSet.{v})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact hasSimplicialHomotopyInverse_of_comp_right_local hContrBase
      (hTerm.symm ▸ hasSimplicialHomotopyInverse_of_isIso_local _)
  have hPbMapInv := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x))
    (t := idB)
    (p' := rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x))
    (t' := 𝟙 _)
    idB (𝟙 _) (𝟙 _) (by simp) (by simp)
    hIdB_inv (hasSimplicialHomotopyInverse_of_isIso_local _)
    (hasSimplicialHomotopyInverse_of_isIso_local _)
  have hEq : rightMappingSpaceMap ι t₀ x =
      hPbMap.isoPullback.hom ≫
        pullback.map (rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)) idB
          (rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)) (𝟙 _)
          (𝟙 _) idB (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (rightMappingSpaceMap π (ι.app (op ⦋0⦌) t₀) (ι.app (op ⦋0⦌) x)) (𝟙 _) := by
    simp [IsPullback.isoPullback_hom_fst]
  rw [hEq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hPbMapInv)
      (simplicialGeometricWeakEquivalences.of_isIso _))

/-- **Link 5 (Fiber inclusion over an initial base vertex).**
If `π : E ⟶ B` is a Cartesian fibration and `b₀` is an initial vertex of `B`, then for any vertex
`t₀` of the fiber `E_{b₀} = pullback π (SSet.const b₀)`, the fiber inclusion `ι : E_{b₀} ⟶ E`
induces a covariant equivalence between `(E_{b₀})_{t₀ /}` and `pullback (E_{t₀ /} ⟶ E) ι`. -/
theorem leftFibrationCovariantZigzag_fiber_undercategory_of_isInitial
    {E B : SSet.{v}} [B.Quasicategory] {π : E ⟶ B} (hπ : IsCartesianFibration π)
    (b₀ : B _⦋0⦌) (hInit : IsInitial B b₀)
    (t₀ : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)) _⦋0⦌) :
    let ι := pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{v}) ⟶ _)))
      ((Over.pullback ι).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ι.app (op ⦋0⦌) t₀) : (Δ[0] : SSet.{v}) ⟶ E)))) := by
  intro ι
  have : InnerFibration π := hπ.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration π
  have : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{v}) ⟶ B)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd π _)
  have hId := pointUnderComparison_pullback_zigzag ι t₀ (𝟙 _) fun x ↦
    simplicialGeometricWeakEquivalences_rightMappingSpaceMap_fiber_of_isInitial hπ b₀ hInit t₀ x
  have hP : leftFibrations (simplicialUndercategoryProjection
      (SSet.const t₀ : (Δ[0] : SSet.{v}) ⟶ pullback π (SSet.const b₀))) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h1 := LeftFibrationCovariantZigzag.of_iso
    ((Over.pullbackId).app (Over.mk (simplicialUndercategoryProjection
      (SSet.const t₀ : (Δ[0] : SSet.{v}) ⟶ pullback π (SSet.const b₀))))).symm
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP)
  have h2 : LeftFibrationCovariantZigzag
      ((Over.pullback (𝟙 _ ≫ ι)).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ι.app (op ⦋0⦌) t₀) : (Δ[0] : SSet.{v}) ⟶ E))))
      ((Over.pullback ι).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ι.app (op ⦋0⦌) t₀) : (Δ[0] : SSet.{v}) ⟶ E)))) := by
    let Q₀ := Over.mk (simplicialUndercategoryProjection
      (SSet.const (ι.app (op ⦋0⦌) t₀) : (Δ[0] : SSet.{v}) ⟶ E))
    have hQ₀ : leftFibrations Q₀.hom :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    have hQ₁ : leftFibrations ((Over.pullback (𝟙 _ ≫ ι)).obj Q₀).hom :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ₀
    exact LeftFibrationCovariantZigzag.of_iso
      (((Over.pullbackComp (𝟙 _) ι).app Q₀) ≪≫ ((Over.pullbackId).app ((Over.pullback ι).obj Q₀)))
      hQ₁
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hId h2)

end

end HigherToposTheory.ToposShape
