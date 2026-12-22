module

public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Restrictions of diagram categories along cell attachments

The pushouts and skeletal colimits used in HTT Proposition 5.3.4.13
(April 2017, printed pp. 399–401) give limits of the original diagram
categories, with the actual restriction maps as projections.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The functor contravariantly taking a simplicial set to its actual
diagram category in a fixed simplicial set. -/
abbrev diagramCategories (C : SSet.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} :=
  internalHom.flip.obj C

/-- The vertex of the diagram category corresponding to the original map. -/
abbrev diagramPoint {K C : SSet.{u}} (p : K ⟶ C) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry (fst K Δ[0] ≫ p)

/-- The reviewed curry formula describes the shared diagram-category point. -/
theorem diagramPoint_eq_functionSpaceDiagramPoint {K C : SSet.{u}} (p : K ⟶ C) :
    diagramPoint p = LeanFormalizations.Quasicategories.functionSpaceDiagramPoint p := by
  apply uncurry_injective
  rw [uncurry_curry]
  simpa only [stdSimplex.isTerminalObj₀.hom_ext
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 (Δ[0] : SSet.{u})),
    Category.id_comp] using
      (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint p (Δ[0] : SSet.{u})).symm

/-- Restriction of a diagram category sends the displayed vertex to the
displayed restriction of the original simplicial map. -/
@[reassoc]
theorem diagramPoint_pre {A B C : SSet.{u}} (i : A ⟶ B) (p : B ⟶ C) :
    diagramPoint p ≫ (pre i).app C = diagramPoint (i ≫ p) := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

/-- Restricting simplicial diagrams to any simplicial subshape is a
categorical fibration, for quasicategory-valued diagrams. -/
theorem categoricalFibrations_diagramRestriction {A B C : SSet.{u}}
    [C.Quasicategory] (i : A ⟶ B) [Mono i] :
    categoricalFibrations ((pre i).app C) :=
  SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono i C)

/-- Evaluating at a specified vertex, with the original point cotensor
identification, evaluates the original map at that vertex. -/
theorem diagramPoint_eval {B C : SSet.{u}} (p : B ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ B) :
    diagramPoint p ≫ (pre x).app C ≫
      LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app C = x ≫ p := by
  rw [← Category.assoc, diagramPoint_pre]
  let e := LeanFormalizations.Quasicategories.pointCotensorNatIso
  let f := diagramPoint (x ≫ p)
  have hx : e.hom.app C =
      CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 ((ihom Δ[0]).obj C)) ≫
      (ihom.ev Δ[0]).app C :=
    LeanFormalizations.Quasicategories.pointCotensorNatIso_hom_app C
  rw [hx, ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  have hw : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) f =
      CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) ≫ (Δ[0] ◁ f) := by
    rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp,
      stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _)]
  change CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) f ≫ (ihom.ev Δ[0]).app C = _
  rw [hw, Category.assoc, ← uncurry_eq, show uncurry f = _ from uncurry_curry _,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- The ordinary limit of the actual restriction diagram of categories is
the category on the given colimit shape. This applies to coproducts and to
the countable skeletal filtration with its original inclusions. -/
def isLimit_diagramCategories_of_isColimit {J : Type v} [Category.{w} J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (C : SSet.{u}) :
    IsLimit ((diagramCategories C).mapCone c.op) := by
  let cocone (s : Cone (F.op ⋙ diagramCategories C)) : Cocone (F ⋙ tensorRight s.pt) :=
      { pt := C
        ι :=
          { app j := uncurry (s.π.app (op j))
            naturality j k f := by
              let m : s.pt ⟶ (ihom (F.obj k)).obj C := s.π.app (op k)
              let n : s.pt ⟶ (ihom (F.obj j)).obj C := s.π.app (op j)
              have h : m ≫ (pre (F.map f)).app C = n := s.w f.op
              change (F.map f ▷ s.pt) ≫ uncurry m = uncurry n ≫ 𝟙 C
              rw [Category.comp_id]
              have hu : uncurry (m ≫ (pre (F.map f)).app C) = (F.map f ▷ s.pt) ≫ uncurry m := by
                rw [uncurry_pre_app]
              exact hu.symm.trans (congrArg uncurry h) } }
  let extend (s : Cone (F.op ⋙ diagramCategories C)) : s.pt ⟶ (ihom c.pt).obj C :=
    curry ((isColimitOfPreserves (tensorRight s.pt) hc).desc (cocone s))
  refine IsLimit.mk extend ?_ ?_
  · intro s j
    apply uncurry_injective
    change uncurry (extend s ≫ (pre (c.ι.app j.unop)).app C) = _
    rw [uncurry_pre_app]
    dsimp only [extend]
    rw [uncurry_curry]
    exact (isColimitOfPreserves (tensorRight s.pt) hc).fac (cocone s) j.unop
  · intro s m hm
    change s.pt ⟶ (ihom c.pt).obj C at m
    apply uncurry_injective
    apply (isColimitOfPreserves (tensorRight s.pt) hc).hom_ext
    intro j
    change (c.ι.app j ▷ s.pt) ≫ uncurry m = (c.ι.app j ▷ s.pt) ≫ uncurry (extend s)
    rw [← uncurry_pre_app, ← uncurry_pre_app]
    have he : m ≫ (pre (c.ι.app j)).app C = s.π.app (op j) := hm (op j)
    rw [he, uncurry_pre_app]
    dsimp only [extend]
    rw [uncurry_curry]
    exact ((isColimitOfPreserves (tensorRight s.pt) hc).fac (cocone s) j).symm


/-- The actual skeletal filtration of a diagram shape starts with the
empty subcomplex and attaches all nondegenerate simplices one degree at a time. -/
abbrev diagramSkeletons (K : SSet.{u}) : ℕ ⥤ SSet.{u} :=
  (relativeCellComplex K).F

/-- The given diagram category, with restriction to its actual skeleta,
is the inverse limit of the diagram categories on the skeleta. -/
def diagramSkeletonLimit (K C : SSet.{u}) :
    IsLimit ((diagramCategories C).mapCone (Cocone.mk K (relativeCellComplex K).incl).op) :=
  isLimit_diagramCategories_of_isColimit (relativeCellComplex K).isColimit C

/-- The maps of the actual inverse tower of diagram categories are
categorical fibrations. A map of indices is sent to restriction along
the corresponding skeletal inclusion. -/
theorem categoricalFibrations_diagramSkeletonMap (K C : SSet.{u}) [C.Quasicategory]
    {m n : ℕ} (i : m ⟶ n) :
    categoricalFibrations (((diagramSkeletons K).op ⋙ diagramCategories C).map i.op) := by
  let j : (diagramSkeletons K).obj m ⟶ (diagramSkeletons K).obj n :=
    Subcomplex.homOfLE ((skeletonOfMono (⊥ : K.Subcomplex).ι).monotone (leOfHom i))
  let : Mono j := show Mono (Subcomplex.homOfLE
    ((skeletonOfMono (⊥ : K.Subcomplex).ι).monotone (leOfHom i))) from inferInstance
  exact categoricalFibrations_diagramRestriction j

/-- Each cell index of a `κ`-small diagram shape is a nondegenerate simplex
of that same shape, so each attachment has fewer than `κ` summands. -/
theorem hasCardinalLT_diagramSkeletonCells {K : SSet.{u}} {κ : Cardinal.{v}}
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (n : ℕ) :
    HasCardinalLT (relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι n) κ :=
  hK.of_injective (fun c ↦ SSet.N.mk c.simplex c.nonDegenerate) fun c₁ c₂ h ↦ by
    ext
    exact (SSet.S.ext_iff _ _).1 ((SSet.N.ext_iff _ _).1 h)


private abbrev diagramSkeleton (K : SSet.{u}) (n : ℕ) : K.Subcomplex :=
  skeletonOfMono (⊥ : K.Subcomplex).ι n

/-- A closure property of simplicial diagram shapes holds for every
`κ`-small shape if it holds for simplices and is stable under the
attachments and tower used in HTT Proposition 5.3.4.13. The tower is
required only when the cardinal is strictly greater than `Cardinal.aleph0`. -/
theorem diagramShape_induction_of_skeleton {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    (P : SSet.{u} → Prop)
    (hIso : ∀ {A B : SSet.{u}}, (A ≅ B) → P A → P B)
    (hInitial : ∀ {A : SSet.{u}}, IsInitial A → P A)
    (hSimplex : ∀ n : ℕ, P (Δ[n] : SSet.{u}))
    (hSigma : ∀ {I : Type u}, HasCardinalLT I κ →
      ∀ F : I → SSet.{u}, (∀ i, P (F i)) → P (∐ F))
    (hPushout : ∀ {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D},
      IsPushout f g i j → Mono g → P A → P B → P C → P D)
    (hTower : Cardinal.aleph0 < κ → ∀ K : SSet.{u}, LeanFormalizations.Quasicategories.IsKappaSmall K κ →
      (∀ n, P ((diagramSkeletons K).obj n)) → P K)
    (K : SSet.{u}) (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) : P K := by
  have skel_top (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] : diagramSkeleton K d = ⊤ := by
    apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2
    intro n hn x hx
    rw [SSet.skeletonOfMono_obj_eq_top _ hn]
    exact Set.mem_univ _
  have skeleta (n : ℕ) : ∀ K : SSet.{u}, LeanFormalizations.Quasicategories.IsKappaSmall K κ →
      P (diagramSkeleton K n : SSet.{u}) := by
    induction n with
    | zero =>
      intro K _
      exact hInitial (Subcomplex.isInitialBot.ofIso
        (Subcomplex.eqToIso (show (⊥ : K.Subcomplex) = diagramSkeleton K 0 from by simp [diagramSkeleton])))
    | succ n ih =>
      intro K hK
      let g : (⊥ : K.Subcomplex).toSSet ⟶ K := (⊥ : K.Subcomplex).ι
      have hCells := hasCardinalLT_diagramSkeletonCells hK n
      have hMono : Mono (relativeCellComplexOfMono.l g n) :=
        (relativeCellComplexOfMono.isPullback g n).mono_snd_of_mono
      apply hPushout (relativeCellComplexOfMono.isPushout g n) hMono
      · apply hSigma hCells
        intro j
        let B : SSet.{u} := ∂Δ[n]
        let e : (diagramSkeleton B n : SSet.{u}) ≅ B :=
          Subcomplex.eqToIso (skel_top B n) ≪≫ Subcomplex.topIso B
        have hs : LeanFormalizations.Quasicategories.IsKappaSmall (Δ[n] : SSet.{u}) κ :=
          hasCardinalLT_of_finite (Δ[n] : SSet.{u}).N κ hκ
        exact hIso e (ih B (hs.of_mono (boundary n).ι))
      · exact ih K hK
      · exact hSigma hCells _ (fun _ ↦ hSimplex n)
  rcases eq_or_lt_of_le hκ with h | h
  · let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 (h.symm ▸ hK)
    obtain ⟨n, hn⟩ := K.hasDimensionLT_of_finite
    let : K.HasDimensionLT n := hn
    exact hIso (Subcomplex.eqToIso (skel_top K n) ≪≫ Subcomplex.topIso K) (skeleta n K hK)
  · exact hTower h K hK (fun n ↦ skeleta n K hK)

end

end HigherToposTheory
