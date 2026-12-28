module

public import HigherToposTheory.Chapter7.DisjointEtaleChartColimitMap
public import HigherToposTheory.Chapter7.DisjointGeometricEtaleLocalEquivalences
import all HigherToposTheory.Chapter7.SplitHypercoverResolution

/-! Resolve the original affine hypercover using only cells on the actual
geometric charts. This supplies the object-refinement input for a restriction
to chart-generated stages. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.HypercoverIndex HigherToposTheory.StrictLocalLifting
open HigherToposTheory.HypercoverFiniteRefinement
open HigherToposTheory.SplitHypercoverResolution
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]

private abbrev AffinePresheaf := (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}

private def chartSelection (B : AffinePresheaf K) : Assembly.Selection B :=
  fun S n ↦
    { indices := Σ i : I, Σ β : (∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op (smallAffineSummand K i)),
        {b : Δ[n] ⟶ B.obj (op (smallAffineSummand K i)) //
          β ≫ S.r.app (op (smallAffineSummand K i)) = (SSet.boundary n).ι ≫ b}
      cell := fun c ↦ ⟨smallAffineSummand K c.1, c.2.1, c.2.2⟩ }

/-- The split cell resolution with attachments over geometric chart objects. -/
def chartResolution (B : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}) : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u} :=
  Assembly.resolution B (chartSelection K B)

/-- The original target of the chart resolution is retained. -/
def chartResolutionToBase (B : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}) : chartResolution K B ⟶ B :=
  Assembly.toBase B (chartSelection K B)

omit [Finite I] in
private theorem chartResolution_lift (B : AffinePresheaf K) (i : I) (n : ℕ)
    (β : (∂Δ[n] : SSet.{u}) ⟶ (chartResolution K B).obj (op (smallAffineSummand K i)))
    (b : Δ[n] ⟶ B.obj (op (smallAffineSummand K i)))
    (h : β ≫ (chartResolutionToBase K B).app (op (smallAffineSummand K i)) = (SSet.boundary n).ι ≫ b) :
    ∃ l : Δ[n] ⟶ (chartResolution K B).obj (op (smallAffineSummand K i)),
      (SSet.boundary n).ι ≫ l = β ∧ l ≫ (chartResolutionToBase K B).app (op (smallAffineSummand K i)) = b := by
  let sel := chartSelection K B
  let T := op (smallAffineSummand K i)
  obtain ⟨β', hβ'⟩ := exists_boundary_lift ((Assembly.stageι B sel n).app T)
    (fun m ↦ Assembly.stageι_injective n T m)
    (fun m hm ↦ Assembly.stageι_surjective n T (op ⦋m⦌) hm) β
  have hs : β' ≫ (Assembly.stage B sel n).r.app T = (SSet.boundary n).ι ≫ b := by
    change β ≫ (Assembly.toBase B sel).app T = _ at h
    rw [← Assembly.stageι_toBase, NatTrans.comp_app, ← Category.assoc, hβ']
    exact h
  let c : (sel (Assembly.stage B sel n) n).indices := ⟨i, β', b, hs⟩
  obtain ⟨fac₀, fac₁⟩ := Assembly.cell_lift (sel := sel) c
  exact ⟨_, fac₀.trans hβ', fac₁⟩

variable [∀ i, IsSepClosed (K i)]

omit [Finite I] in
/-- The chart-only attachment map is a strict local acyclic fibration on the
original affine site. A chart cover gives the required actual local lifts. -/
theorem chartResolutionToBase_local (B : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}) :
    StrictLocalAcyclic (smallAffineTopology K) (chartResolutionToBase K B) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T β b h
  refine ⟨Sieve.coverByImage (smallAffineBasis K) T, (smallAffineBasis K).is_cover_of_isCoverDense _ _,
    fun V g hg ↦ ?_⟩
  rcases hg with ⟨⟨⟨i⟩, s, t, rfl⟩⟩
  change V ⟶ smallAffineSummand K i at s
  change smallAffineSummand K i ⟶ T at t
  let W := chartResolution K B
  let p := chartResolutionToBase K B
  have hs : (β ≫ W.map t.op) ≫ p.app (op (smallAffineSummand K i)) =
      (SSet.boundary n).ι ≫ (b ≫ B.map t.op) := by
    rw [Category.assoc, p.naturality, ← Category.assoc]
    exact (congrArg (· ≫ B.map t.op) h).trans (Category.assoc _ _ _)
  obtain ⟨l, h₀, h₁⟩ := chartResolution_lift K B i n _ _ hs
  refine ⟨l ≫ W.map s.op, ?_, ?_⟩
  · change (SSet.boundary n).ι ≫ l ≫ W.map s.op = β ≫ W.map ((s ≫ t).op)
    rw [← Category.assoc, h₀, Category.assoc, op_comp, Functor.map_comp]
  · change (l ≫ W.map s.op) ≫ p.app (op V) = b ≫ B.map (s ≫ t).op
    rw [Category.assoc, p.naturality, ← Category.assoc, h₁, Category.assoc, op_comp, Functor.map_comp]

/-- The prescribed resolution over every original split affine hypercover. -/
def chartRefinementStage (a : OriginalHypercover K) : OriginalHypercover K :=
  ofAugmentation (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
    (chartResolutionToBase K a.obj.left ≫ a.obj.hom)
    ⟨⟨(chartResolutionToBase_local K _).comp a.property.1.1, Assembly.levels_isCoproduct⟩,
      Assembly.splitting _ _, Assembly.nondegenerate_isCoproduct⟩

/-- Its refinement is the actual local-acyclic projection to the given cover. -/
def chartRefinement (a : OriginalHypercover K) : chartRefinementStage K a ⟶ a :=
  ObjectProperty.homMk (Over.homMk (chartResolutionToBase K a.obj.left) rfl)

/-- A split affine hypercover level is generated by charts if its actual
presheaf of simplices has a coproduct presentation by the chart representables. -/
def ChartGenerated (a : OriginalHypercover K) : Prop :=
  ∀ m : ℕ, ∃ (L : Type u) (q : L → I),
    Nonempty ((levels a.obj.left).obj (op ⦋m⦌) ≅ ∐ fun l ↦ yoneda.obj (smallAffineSummand K (q l)))

/-- The given cell assembly exhibits chart generators in every degree, with
the original degeneracy and restriction operations. -/
theorem chartRefinementStage_generated (a : OriginalHypercover K) :
    ChartGenerated K (chartRefinementStage K a) := by
  intro m
  let B := a.obj.left
  let sel := chartSelection K B
  let L := Σ k, Σ _ : (sel (Assembly.stage B sel k) k).indices,
    {A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom}
  let q : L → I := fun l ↦ l.2.1.1
  let X := (levels (Assembly.resolution B sel)).obj (op ⦋m⦌)
  let x (l : L) : X.obj (op (smallAffineSummand K (q l))) :=
    ((Assembly.stageι B sel (l.1 + 1)).app _).app _
      (Sum.inr ⟨l.2.1, 𝟙 _, l.2.2⟩ : _ ⊕ _)
  let c : Cofan (fun l : L ↦ yoneda.obj (smallAffineSummand K (q l))) :=
    Cofan.mk X (fun l ↦ yonedaEquiv.symm (x l))
  refine ⟨L, q, ⟨(isColimitOfBijective c (fun V ↦ ?_)).coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩
  let e : (Σ l : L, V.unop ⟶ smallAffineSummand K (q l)) ≃
      Σ k, Assembly.CellSimplices B sel k V (op ⦋m⦌) :=
    { toFun := fun y ↦ ⟨y.1.1, y.1.2.1, y.2, y.1.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.2⟩, y.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine bijective_of_eq_comp (Assembly.cellDecomp B sel V (op ⦋m⦌)) e
    (Assembly.cellDecomp_bijective (B := B) (sel := sel) V _) ?_
  rintro ⟨⟨k, l, A, hA⟩, g⟩
  change ((Assembly.resolution B sel).map g.op).app (op ⦋m⦌)
      (((Assembly.stageι B sel (k + 1)).app _).app _ (Sum.inr ⟨l, 𝟙 _, A, hA⟩ : _ ⊕ _)) = _
  refine (Assembly.stageι_naturality_apply (k + 1) g.op _ _).trans ?_
  change ((Assembly.stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨l, g ≫ 𝟙 _, A, hA⟩ : _ ⊕ _) =
    ((Assembly.stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨l, g, A, hA⟩ : _ ⊕ _)
  exact congrArg (fun h ↦ ((Assembly.stageι B sel (k + 1)).app V).app (op ⦋m⦌)
    (Sum.inr ⟨l, h, A, hA⟩ : _ ⊕ _)) (Category.comp_id g)

/-- Every original split affine hypercover receives an actual refinement from
a chart-generated split affine hypercover. -/
theorem exists_chartGeneratedRefinement (a : OriginalHypercover K) :
    ∃ b : OriginalHypercover K, ChartGenerated K b ∧ Nonempty (b ⟶ a) :=
  ⟨chartRefinementStage K a, chartRefinementStage_generated K a, ⟨chartRefinement K a⟩⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
