module

public import HigherToposTheory.Chapter4.CoequalizerColimitDecomposition
public import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.FullKappaSmallColimits
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.PushoutPasting
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.InjectiveSimplexNerve

/-!
# Colimits from coequalizers and coproducts

[HTT Proposition 4.4.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=317),
April 2017, printed p. 299. The pushout horn is the coequalizer of the two
source inclusions into the coproduct of its edges. Its cocone is obtained
from a colimit of the induced parallel pair using Proposition 4.4.3.1.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

open DiagramDecomposition

noncomputable section

/-- The original shape for coequalizers in a quasicategory. -/
abbrev coequalizerShape : SSet.{u} := nerve (AsSmall.{u} WalkingParallelPair)

/-- A simplicial set admits coequalizers if every diagram on the walking parallel
pair admits a colimit cocone. -/
def AdmitsCoequalizers (C : SSet.{u}) : Prop :=
  ∀ p : coequalizerShape ⟶ C,
    ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c

namespace CoequalizerCoproductColimits

/-- The two copies of the interval, ordered as the edges `01` and `02` of the horn. -/
abbrev intervals (_ : ULift.{u} Bool) : SSet.{u} := Δ[1]

/-- The two inclusions used in the simplicial coequalizer. -/
def sourceInclusion (b : ULift.{u} Bool) : (Δ[0] : SSet.{u}) ⟶ ∐ intervals.{u} :=
  stdSimplex.δ 1 ≫ Sigma.ι intervals b

private def intervalDegreeIso (d : SimplexCategoryᵒᵖ) :
    (∐ intervals.{u}).obj d ≅ (Σ _ : ULift.{u} Bool, (Δ[1] : SSet.{u}).obj d) :=
  (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) intervals) ≪≫
    Types.coproductIso _

private theorem intervalDegreeIso_ι (d : SimplexCategoryᵒᵖ) (b : ULift.{u} Bool)
    (a : (Δ[1] : SSet.{u}).obj d) :
    (intervalDegreeIso d).hom ((Sigma.ι intervals b).app d a) = ⟨b, a⟩ := by
  let F := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  have h : F.map (Sigma.ι intervals b) ≫ (PreservesCoproduct.iso F intervals).hom =
      Sigma.ι (fun a ↦ F.obj (intervals a)) b := by
    rw [← cancel_mono (PreservesCoproduct.iso F intervals).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    simp
  change ((F.map (Sigma.ι intervals b) ≫ (PreservesCoproduct.iso F intervals).hom ≫
    (Types.coproductIso _).hom) a) = _
  rw [← Category.assoc, h, Types.coproductIso_ι_comp_hom]
  rfl

instance (b : ULift.{u} Bool) : Mono (sourceInclusion b) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  change ((Sigma.ι intervals b).app d) ((stdSimplex.δ (1 : Fin 2)).app d x) =
    ((Sigma.ι intervals b).app d) ((stdSimplex.δ (1 : Fin 2)).app d y) at h
  have he := congrArg ((intervalDegreeIso d).hom) h
  simp only [intervalDegreeIso_ι] at he
  exact (injective_of_mono ((stdSimplex.δ.{u} (1 : Fin 2)).app d)) (by simpa using he)

theorem disjoint_sources :
    Disjoint (Subcomplex.range (sourceInclusion.{u} ⟨false⟩))
      (Subcomplex.range (sourceInclusion.{u} ⟨true⟩)) := by
  rw [disjoint_iff_inf_le]
  rintro d x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  change False
  have h := congrArg (fun z ↦ ((intervalDegreeIso d).hom z).1) (ha.trans hb.symm)
  change ((intervalDegreeIso d).hom ((Sigma.ι intervals.{u} ⟨false⟩).app d _)).1 =
    ((intervalDegreeIso d).hom ((Sigma.ι intervals.{u} ⟨true⟩).app d _)).1 at h
  simp only [intervalDegreeIso_ι] at h
  exact Bool.false_ne_true (congrArg ULift.down h)

/-- The actual coequalizer of the two source inclusions. -/
abbrev hornQuotient : SSet.{u} :=
  coequalizer (sourceInclusion.{u} ⟨false⟩) (sourceInclusion.{u} ⟨true⟩)

/-- The quotient map, with source the literal coproduct of the two intervals. -/
abbrev quotientπ : (∐ intervals.{u}) ⟶ hornQuotient :=
  coequalizer.π (sourceInclusion.{u} ⟨false⟩) (sourceInclusion.{u} ⟨true⟩)

/-- The leg of the original pushout diagram corresponding to an interval summand. -/
def hornEdge (b : ULift.{u} Bool) : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0] :=
  match b.down with
  | false => horn₂₀.ι₀₁
  | true => horn₂₀.ι₀₂

/-- Identifying the two source vertices gives the original pushout horn. -/
def hornQuotientIso : hornQuotient.{u} ≅ (Λ[2, 0] : SSet.{u}) where
  hom := coequalizer.desc (Sigma.desc hornEdge) (by
    simpa [sourceInclusion, hornEdge] using horn₂₀.isPushout.{u}.w)
  inv := horn₂₀.isPushout.{u}.desc (Sigma.ι intervals.{u} ⟨false⟩ ≫ quotientπ)
    (Sigma.ι intervals.{u} ⟨true⟩ ≫ quotientπ) (by
      rw [← Category.assoc, ← Category.assoc]
      exact coequalizer.condition (sourceInclusion.{u} ⟨false⟩) (sourceInclusion.{u} ⟨true⟩))
  hom_inv_id := by
    apply coequalizer.hom_ext
    apply Sigma.hom_ext
    rintro ⟨b⟩
    cases b <;> simp [hornEdge, horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inr_desc]
  inv_hom_id := by
    apply horn₂₀.isPushout.hom_ext
    · simp [hornEdge]
    · simp [hornEdge]

@[reassoc (attr := simp)]
theorem ι_quotientπ_hornQuotientIso (b : ULift.{u} Bool) :
    Sigma.ι intervals b ≫ quotientπ ≫ hornQuotientIso.hom = hornEdge b := by
  simp [hornQuotientIso]

/-- Joining the quotient map with the identity on the apex recovers each entire
cone on an interval, including its cocone legs. -/
@[reassoc]
theorem join_ι_quotientπ_hornQuotientIso (b : ULift.{u} Bool) :
    simplicialJoinBifunctor.{u}.map
        ((Sigma.ι intervals b ≫ quotientπ) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.{u}.map (hornQuotientIso.{u}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    simplicialJoinBifunctor.{u}.map (hornEdge b ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [← simplicialJoinBifunctor.map_comp, prod_comp]
  change simplicialJoinBifunctor.map
    (((Sigma.ι intervals b ≫ quotientπ) ≫ hornQuotientIso.hom) ×ₘ
      (𝟙 (Δ[0] : SSet.{u}) ≫ 𝟙 (Δ[0] : SSet.{u}))) = _
  rw [Category.assoc, ι_quotientπ_hornQuotientIso, Category.id_comp]

open CoequalizerColimitDecomposition

/-- The decomposition of the horn through the coequalizer of the two source inclusions. -/
abbrev hornDecomposition :=
  quotientDiagram (sourceInclusion.{u} ⟨false⟩) (sourceInclusion ⟨true⟩)

private theorem vertexEquiv_apex {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    simplicialJoinInr K Δ[0] ≫ (simplicialUndercategoryVertexEquiv p c).val =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) := by
  have hc : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val =
      (simplicialUndercategoryVertexEquiv p c).val := by
    apply congrArg Subtype.val
    apply (simplicialUndercategoryVertexEquiv p).symm.injective
    rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [← hc, ← simplicialUndercategoryProjection_homEquiv]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Fix colimit cones on the common source and on the coproduct of the two
original edges. The resulting coherent extension retains these cones. Every
colimit cocone on its induced parallel pair lifts through the same extension
and yields a colimit cone on the original pushout horn, with its original
legs and with the apex of the specified coequalizer. -/
theorem exists_pushoutConeComparison {C : SSet.{u}} [C.Quasicategory]
    (p : (Λ[2, 0] : SSet.{u}) ⟶ C)
    (cA : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ C)
    (cK : simplicialRightCone (∐ intervals.{u}) ⟶ C)
    (hA : simplicialJoinInl _ Δ[0] ≫ cA =
      stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ p)
    (hK : simplicialJoinInl _ Δ[0] ≫ cK = Sigma.desc (fun b ↦ hornEdge b ≫ p))
    (hcA : IsColimitDiagram cA) (hcK : IsColimitDiagram cK) :
    ∃ (P : decompositionSSet hornDecomposition.{u} ⟶ C)
      (hP : prefixInclusion hornDecomposition ≫ P = hornQuotientIso.hom ≫ p),
      coneMap hornDecomposition ⟨WalkingParallelPair.zero⟩ ≫ P = cA ∧
      coneMap hornDecomposition ⟨WalkingParallelPair.one⟩ ≫ P = cK ∧
      let j := nerveInclusion hornDecomposition
      let r := simplicialUndercategoryChange (r := hornQuotientIso.hom ≫ p) P
        (prefixInclusion hornDecomposition) (𝟙 C)
        (by rw [Category.comp_id, hP])
      let s := simplicialUndercategoryChange (r := j ≫ P) P j (𝟙 C) (by rw [Category.comp_id])
      ∀ (c : (simplicialUndercategory (j ≫ P)) _⦋0⦌), IsInfinityColimit (j ≫ P) c →
        ∃ (d : (simplicialUndercategory P) _⦋0⦌)
          (q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ C),
          s.app (op ⦋0⦌) d = c ∧
          simplicialJoinBifunctor.map (hornQuotientIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q =
            (simplicialUndercategoryVertexEquiv _ (r.app (op ⦋0⦌) d)).val ∧
          simplicialJoinInl _ Δ[0] ≫ q = p ∧
          IsColimitDiagram q ∧
          (∀ b, simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
            simplicialJoinBifunctor.map (hornEdge b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q =
              hornEdge b ≫ p) ∧
          simplicialJoinInr _ Δ[0] ≫ q =
            SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection (j ≫ P)).app (op ⦋0⦌) c) := by
  let p' := hornQuotientIso.hom ≫ p
  have hA' : simplicialJoinInl _ Δ[0] ≫ cA = (sourceInclusion.{u} ⟨false⟩ ≫ quotientπ) ≫ p' := by
    simpa [p', sourceInclusion, hornEdge] using hA
  have hK' : simplicialJoinInl _ Δ[0] ≫ cK = quotientπ ≫ p' := by
    rw [hK]
    apply Sigma.hom_ext
    intro b
    simp [p']
  obtain ⟨P, hP, hPA, hPK, _, hs, hproj, hcol⟩ :=
    exists_coequalizer_comparison _ _ disjoint_sources p' cA cK hA' hK' hcA hcK
  refine ⟨P, hP, hPA, hPK, ?_⟩
  dsimp only
  intro c hc
  obtain ⟨d, hd⟩ := trivialKanFibrations_surjective_zero hs c
  let r := simplicialUndercategoryChange (r := p') P (prefixInclusion hornDecomposition)
    (𝟙 C) (by rw [Category.comp_id, hP])
  let q' := simplicialUndercategoryVertexEquiv p' (r.app (op ⦋0⦌) d)
  let e := hornQuotientIso.{u}
  let q := simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q'.val
  have hq : simplicialJoinInl _ Δ[0] ≫ q = p := by
    change simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q'.val) = p
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, q'.property]
    exact e.inv_hom_id_assoc p
  have hq' : IsColimitDiagram q'.val :=
    (isInfinityColimit_iff_isColimitDiagram _ _).1 ((hcol d).2 (hd.symm ▸ hc))
  have hquot : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q = q'.val := by
    change simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q'.val) = q'.val
    have he : (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        𝟙 (hornQuotient.{u}, (Δ[0] : SSet.{u})) := by
      rw [prod_comp, prod_id]
      exact Prod.ext e.hom_inv_id (Category.id_comp _)
    rw [← Functor.map_comp_assoc, he, simplicialJoinBifunctor.map_id, Category.id_comp]
  refine ⟨d, q, hd, hquot, hq, (isColimitDiagram_iff_of_iso e.symm q'.val).1 hq', ?_, ?_⟩
  · intro b
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hq]
  · have hv := ConcreteCategory.congr_hom (congr_app hproj (op ⦋0⦌)) d
    change (simplicialUndercategoryProjection p').app (op ⦋0⦌) (r.app (op ⦋0⦌) d) = _ at hv
    rw [NatTrans.comp_app, comp_apply, hd] at hv
    change simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q'.val) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, vertexEquiv_apex, hv]

/-- Coequalizers and coproducts of two objects suffice to construct pushouts.
Here the coproducts come from the stated `κ`-small coproduct hypothesis. -/
theorem admitsPushouts_of_admitsCoequalizers {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    (hCoeq : AdmitsCoequalizers C) (hCoprod : AdmitsKappaSmallCoproducts C κ) :
    AdmitsPushouts C := by
  intro p
  obtain ⟨cA, hA, hcA⟩ := exists_isColimitDiagram_stdSimplex 0 (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ p)
  obtain ⟨cK, hK, hcK⟩ := exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts
    hCoprod (hasCardinalLT_of_finite (ULift.{u} Bool) κ hκ)
    (fun _ ↦ exists_isColimitDiagram_stdSimplex 1) (Sigma.desc fun b ↦ hornEdge b ≫ p)
  obtain ⟨P, _, _, _, h⟩ := exists_pushoutConeComparison p cA cK hA hK hcA hcK
  obtain ⟨c, hc⟩ := hCoeq (nerveInclusion hornDecomposition ≫ P)
  obtain ⟨_, q, _, _, hq, hcol, _, _⟩ := h c hc
  exact ⟨q, hq, hcol⟩

end CoequalizerCoproductColimits

private def parallelPairRank (x : AsSmall.{u} WalkingParallelPair) : Fin 2 :=
  match (ULift.down x : WalkingParallelPair) with
  | .zero => 0
  | .one => 1

private theorem parallelPairRank_le {x y : AsSmall.{u} WalkingParallelPair} (f : x ⟶ y) :
    parallelPairRank x ≤ parallelPairRank y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨f⟩ := f
  change WalkingParallelPairHom x y at f
  cases f <;> simp [parallelPairRank]

private theorem parallelPair_eqToHom_of_rank_eq {x y : AsSmall.{u} WalkingParallelPair}
    (f : x ⟶ y) (h : parallelPairRank x = parallelPairRank y) :
    ∃ e : x = y, f = eqToHom e := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨f⟩ := f
  change WalkingParallelPairHom x y at f
  cases f with
  | left => simp [parallelPairRank] at h
  | right => simp [parallelPairRank] at h
  | id x => exact ⟨rfl, rfl⟩

private theorem coequalizerShape_hasDimensionLT : coequalizerShape.{u}.HasDimensionLT 2 where
  degenerate_eq_top n hn := by
    ext c
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true, mem_degenerate_iff_notMem_nonDegenerate]
    intro hc
    have h := InjectiveSimplexCategory.strictMono_rank_of_nonDegenerate parallelPairRank parallelPairRank_le
      parallelPair_eqToHom_of_rank_eq c hc
    have hd := Fintype.card_le_of_injective _ h.injective
    simp only [Fintype.card_fin] at hd
    omega

/-- The literal parallel-pair nerve has only finitely many nondegenerate simplices.
Nondegenerate chains have length at most one, with the two labelled arrows in degree one. -/
theorem finite_coequalizerShape : coequalizerShape.{u}.Finite := by
  let := coequalizerShape_hasDimensionLT.{u}
  apply finite_of_hasDimensionLT _ 2
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · have h₀ : Finite (coequalizerShape.{u} _⦋0⦌) := by
      refine Finite.of_surjective
        (fun b : Bool ↦ ComposableArrows.mk₀ (C := AsSmall.{u} WalkingParallelPair)
          (if b then ⟨.one⟩ else ⟨.zero⟩)) ?_
      intro c
      obtain ⟨⟨x⟩, rfl⟩ := ComposableArrows.mk₀_surjective c
      cases x
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    infer_instance
  · let x : AsSmall.{u} WalkingParallelPair := ⟨.zero⟩
    let y : AsSmall.{u} WalkingParallelPair := ⟨.one⟩
    have h₁ : Finite (coequalizerShape.{u} _⦋1⦌) := by
      refine Finite.of_surjective
        (![ComposableArrows.mk₁ (𝟙 x), ComposableArrows.mk₁ (𝟙 y),
          ComposableArrows.mk₁ (X₀ := x) (X₁ := y) ⟨.left⟩,
          ComposableArrows.mk₁ (X₀ := x) (X₁ := y) ⟨.right⟩] :
          Fin 4 → coequalizerShape.{u} _⦋1⦌) ?_
      intro c
      obtain ⟨⟨a⟩, ⟨b⟩, ⟨f⟩, rfl⟩ := ComposableArrows.mk₁_surjective c
      change WalkingParallelPairHom a b at f
      cases f with
      | left => exact ⟨2, rfl⟩
      | right => exact ⟨3, rfl⟩
      | id =>
        cases a
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    infer_instance

/-- The original coequalizer shape is small at every regular cardinal. -/
theorem hasCardinalLT_coequalizerShape {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HasCardinalLT coequalizerShape.{u}.N κ :=
  haveI := finite_coequalizerShape.{u}
  hasCardinalLT_of_finite _ κ hκ.aleph0_le


/-- **HTT Proposition 4.4.3.2.** A quasicategory admits colimits of all
`κ`-small shapes if and only if it admits coequalizers and `κ`-small coproducts,
where `κ` is a regular cardinal in an independent universe. -/
theorem isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaClosed C κ ↔ AdmitsCoequalizers C ∧ AdmitsKappaSmallCoproducts C κ := by
  constructor
  · intro h
    exact ⟨fun p ↦ h.exists_colimit (hasCardinalLT_coequalizerShape hκ) p,
      fun _ hA X ↦ h.exists_colimit (hasCardinalLT_discreteNerve_nonDegenerate hA) (discreteDiagram X)⟩
  · rintro ⟨hCoeq, hCoprod⟩
    exact isKappaClosed_of_admitsKappaSmallCoproducts hκ
      (CoequalizerCoproductColimits.admitsPushouts_of_admitsCoequalizers hκ.aleph0_le hCoeq hCoprod)
      hCoprod

end
end HigherToposTheory
