module

public import HigherToposTheory.Chapter4.CoequalizerColimitDecomposition
public import HigherToposTheory.Chapter4.FullKappaSmallColimits
import HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter5.KappaClosed
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.CofinalUndercategories
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Full subcategories stable under κ-small colimits

[HTT Proposition 4.4.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=317)
(April 9, 2017, printed p. 299). For a regular cardinal `κ`, a full subcategory of an
∞-category with `κ`-small colimits is stable under those colimits if and only if it is stable
under coequalizers and `κ`-small coproducts.

The pushout horn is the actual simplicial coequalizer of the two initial-vertex embeddings
into the disjoint union of two edges. Proposition 4.4.3.1 transfers a specified colimit
cocone to the resulting parallel pair, preserving its apex. Propositions 4.4.2.6 and
4.4.2.7 treat the finite-dimensional case via the full inclusion. For a larger shape,
Corollary 4.2.3.10 identifies its colimits with the colimits of the skeletal sequence at the
same apex. Restriction to the cofinal Nat spine brings the diagram back to dimension one.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev edges (_ : ULift.{u} Bool) : SSet.{u} := Δ[1]
private abbrev j₀ : (Δ[0] : SSet.{u}) ⟶ ∐ edges.{u} :=
  stdSimplex.δ (1 : Fin 2) ≫ Sigma.ι edges.{u} ⟨false⟩
private abbrev j₁ : (Δ[0] : SSet.{u}) ⟶ ∐ edges.{u} :=
  stdSimplex.δ (1 : Fin 2) ≫ Sigma.ι edges.{u} ⟨true⟩

private def hornEdges : (∐ edges.{u}) ⟶ (Λ[2, 0] : SSet.{u}) :=
  Sigma.desc fun b ↦ if b.down then horn₂₀.ι₀₂ else horn₂₀.ι₀₁

private theorem hornEdges_left :
    Sigma.ι edges.{u} ⟨false⟩ ≫ hornEdges = horn₂₀.ι₀₁ := by
  simp [hornEdges]

private theorem hornEdges_right :
    Sigma.ι edges.{u} ⟨true⟩ ≫ hornEdges = horn₂₀.ι₀₂ := by
  simp [hornEdges]

private theorem hornEdges_equalizes :
    j₀ ≫ hornEdges.{u} = j₁ ≫ hornEdges := by
  rw [j₀, j₁, Category.assoc, Category.assoc, hornEdges_left, hornEdges_right]
  exact horn₂₀.isPushout.w

private abbrev hornCofork : Cofork j₀.{u} j₁ := Cofork.ofπ hornEdges hornEdges_equalizes

private def hornCoforkColimit : IsColimit hornCofork.{u} := by
  let horn := horn₂₀.isPushout.{u}
  have w (s : Cofork j₀.{u} j₁) :
      stdSimplex.δ (1 : Fin 2) ≫ (Sigma.ι edges.{u} ⟨false⟩ ≫ s.π) =
      stdSimplex.δ (1 : Fin 2) ≫ (Sigma.ι edges.{u} ⟨true⟩ ≫ s.π) := by
    simpa only [j₀, j₁, Category.assoc] using s.condition
  let lift (s : Cofork j₀.{u} j₁) := horn.desc _ _ (w s)
  refine Cofork.IsColimit.mk _ lift (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · change hornEdges ≫ lift s = s.π
    apply Sigma.hom_ext
    rintro ⟨b⟩
    cases b
    · rw [← Category.assoc, hornEdges_left]
      exact horn.inl_desc _ _ (w s)
    · rw [← Category.assoc, hornEdges_right]
      exact horn.inr_desc _ _ (w s)
  · change hornEdges ≫ m = s.π at hm
    apply horn.hom_ext
    · calc
        _ = (Sigma.ι edges.{u} ⟨false⟩ ≫ hornEdges) ≫ m :=
          congrArg (· ≫ m) hornEdges_left.symm
        _ = Sigma.ι edges.{u} ⟨false⟩ ≫ s.π := by rw [Category.assoc, hm]
        _ = _ := (horn.inl_desc _ _ (w s)).symm
    · calc
        _ = (Sigma.ι edges.{u} ⟨true⟩ ≫ hornEdges) ≫ m :=
          congrArg (· ≫ m) hornEdges_right.symm
        _ = Sigma.ι edges.{u} ⟨true⟩ ≫ s.π := by rw [Category.assoc, hm]
        _ = _ := (horn.inr_desc _ _ (w s)).symm

private def hornQuotient : coequalizer j₀.{u} j₁ ≅ (Λ[2, 0] : SSet.{u}) :=
  (colimit.isColimit _).coconePointUniqueUpToIso hornCoforkColimit

private theorem quotient_hom :
    coequalizer.π j₀.{u} j₁ ≫ hornQuotient.{u}.hom = (hornEdges : _ ⟶ (Λ[2, 0] : SSet.{u})) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

private theorem j_mono (i : ULift.{u} Bool) :
    Mono (stdSimplex.δ (1 : Fin 2) ≫ Sigma.ι edges.{u} i) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro a b _
  apply stdSimplex.ext
  intro k
  exact Subsingleton.elim (α := Fin 1) _ _

private def edgeObjIso (d : SimplexCategoryᵒᵖ) :
    (∐ edges.{u}).obj d ≅ (Σ b : ULift.{u} Bool, (edges.{u} b).obj d) :=
  PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) edges ≪≫
    Types.coproductIso (fun b ↦ (edges.{u} b).obj d)

private theorem edgeObjIso_app (d : SimplexCategoryᵒᵖ) (b : ULift.{u} Bool) (x : (Δ[1] : SSet.{u}).obj d) :
    (edgeObjIso d).hom ((Sigma.ι edges.{u} b).app d x) = ⟨b, x⟩ := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let G := fun b : ULift.{u} Bool ↦ (edges.{u} b).obj d
  have h :
      E.map (Sigma.ι edges.{u} b) ≫ (PreservesCoproduct.iso E edges).hom = Sigma.ι G b := by
    rw [← cancel_mono (PreservesCoproduct.iso E edges).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, PreservesCoproduct.inv_hom]
    exact (Sigma.ι_comp_desc (fun b ↦ E.map (Sigma.ι edges.{u} b)) b).symm
  have e :
      (Sigma.ι edges.{u} b).app d ≫ (edgeObjIso d).hom = ↾fun y ↦ (⟨b, y⟩ : Σ k, G k) := by
    change E.map (Sigma.ι edges.{u} b) ≫ _ ≫ _ = _
    rw [← Category.assoc, h, Types.coproductIso_ι_comp_hom]
  exact ConcreteCategory.congr_hom e x

private theorem j_disjoint :
    Disjoint (Subcomplex.range j₀.{u}) (Subcomplex.range j₁) := by
  rw [disjoint_iff_inf_le]
  rintro d z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have he : (Sigma.ι edges.{u} ⟨false⟩).app d ((stdSimplex.δ (1 : Fin 2)).app d a) =
      (Sigma.ι edges.{u} ⟨true⟩).app d ((stdSimplex.δ (1 : Fin 2)).app d b) :=
    ha.trans hb.symm
  have ht := congrArg (fun w ↦ (edgeObjIso d).hom w) he
  rw [edgeObjIso_app, edgeObjIso_app] at ht
  exact Bool.noConfusion (congrArg (fun w ↦ w.1.down) ht)

private abbrev Apex {B C : SSet.{u}} (p : B ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    C _⦋0⦌ := (simplicialUndercategoryProjection p).app (op ⦋0⦌) c

private theorem vertex_apex {B C : SSet.{u}} (p : B ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    rightConePoint (simplicialUndercategoryVertexEquiv p c).val = Apex p c := by
  unfold rightConePoint
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← simplicialUndercategoryProjection_homEquiv,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem cone_apex {B C : SSet.{u}} (p : simplicialRightCone B ⟶ C) :
    rightConePoint p = p.app (op ⦋0⦌) (simplicialRightConeVertex B) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app B ≫ p) = _
  exact SSet.yonedaEquiv_comp _ _

/-- Every ambient colimit of a diagram of shape `B` in the specified full subcategory
has its apex in that full subcategory. Fullness then gives the entire cone. -/
@[expose] def StableUnderColimitsOfShape {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (B : SSet.{u}) : Prop :=
  ∀ (p : B ⟶ C), SSet.Subcomplex.range p ≤ fullSubcategory C P →
    ∀ (c : (simplicialUndercategory p) _⦋0⦌), IsInfinityColimit p c →
      P (SSet.HomotopyCategory.mk ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c))

/-- The actual simplicial indexing shape for coequalizers. -/
abbrev CoequalizerShape : SSet.{u} := nerve (AsSmall.{u} WalkingParallelPair)

section ParallelPair
set_option backward.isDefEq.respectTransparency false

private abbrev Pair := AsSmall.{u} WalkingParallelPair

private def pairObj (x : Pair.{u}) : WalkingParallelPair :=
  (AsSmall.down : Pair.{u} ⥤ WalkingParallelPair).obj x

private theorem pairObj_injective : Function.Injective (pairObj.{u}) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change x = y at h
  cases h
  rfl

private theorem parallel_end_hom (x : Pair.{u}) : Subsingleton (x ⟶ x) := by
  constructor
  rintro ⟨f⟩ ⟨g⟩
  change WalkingParallelPairHom (pairObj x) (pairObj x) at f g
  rcases x with ⟨x⟩
  cases x <;> cases f <;> cases g <;> rfl

private theorem walking_degenerate {n : ℕ} (s : ComposableArrows Pair.{u} (n + 1))
    (i : Fin (n + 1)) (hi : s.obj i.castSucc = s.obj i.succ) :
    s ∈ (nerve Pair.{u}).degenerate (n + 1) := by
  let t : ComposableArrows Pair.{u} (n + 1) :=
    (nerve Pair.{u}).σ i ((nerve Pair.{u}).δ i.castSucc s)
  have hw (j : Fin (n + 2)) : j ≤ i.castSucc.succAbove (i.predAbove j) := by
    by_cases h : j = i.castSucc
    · subst j
      simp [Fin.castSucc_le_succ]
    · rw [Fin.succAbove_predAbove h]
  have hobj (j : Fin (n + 2)) : s.obj j = t.obj j := by
    change s.obj j = s.obj (i.castSucc.succAbove (i.predAbove j))
    by_cases h : j = i.castSucc
    · subst j
      simpa using hi
    · rw [Fin.succAbove_predAbove h]
  have hmap (j : Fin (n + 2)) :
      s.map (homOfLE (hw j)) = eqToHom (hobj j) := by
    have : Subsingleton (s.obj j ⟶ t.obj j) := by
      rw [← hobj j]
      exact parallel_end_hom _
    exact this.elim _ _
  have hs : s = t := by
    let e : s ≅ t := NatIso.ofComponents (fun j ↦ eqToIso (hobj j)) (fun {j k} f ↦ by
      change s.map f ≫ eqToHom (hobj k) = eqToHom (hobj j) ≫ t.map f
      rw [← hmap, ← hmap, ← Functor.map_comp]
      change s.map (f ≫ homOfLE (hw k)) = s.map (homOfLE (hw j)) ≫ s.map _
      rw [← Functor.map_comp]
      congr 1)
    exact Functor.ext_of_iso e hobj (fun _ ↦ rfl)
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  exact ⟨i, ⟨(nerve Pair.{u}).δ i.castSucc s, hs.symm⟩⟩

private theorem no_edge_from_one_to_zero
    {x y : Pair.{u}} (h : pairObj x = WalkingParallelPair.one) (h' : pairObj y = WalkingParallelPair.zero)
    (f : x ⟶ y) : False := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  change x = _ at h
  change y = _ at h'
  subst x y
  obtain ⟨f⟩ := f
  change WalkingParallelPairHom WalkingParallelPair.one WalkingParallelPair.zero at f
  cases f

private instance : (nerve Pair.{u}).HasDimensionLT 2 := by
  constructor
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  apply Set.eq_univ_of_forall
  intro s
  let i : Fin (m + 2) := 0
  let j : Fin (m + 2) := 1
  by_cases h : s.obj i.castSucc = s.obj i.succ
  · exact walking_degenerate s i h
  apply walking_degenerate s j
  have h01 : pairObj (s.obj i.castSucc) ≠ pairObj (s.obj i.succ) := fun h' ↦ h (pairObj_injective h')
  have h1 : pairObj (s.obj j.castSucc) = WalkingParallelPair.one := by
    change pairObj (s.obj i.succ) = _
    cases e0 : pairObj (s.obj i.castSucc) <;> cases e1 : pairObj (s.obj i.succ)
    · exact (h01 (e0.trans e1.symm)).elim
    · rfl
    · exact (no_edge_from_one_to_zero e0 e1 (s.map (homOfLE i.castSucc_le_succ))).elim
    · rfl
  cases e : pairObj (s.obj j.succ)
  · exact (no_edge_from_one_to_zero h1 e (s.map (homOfLE j.castSucc_le_succ))).elim
  · exact pairObj_injective (h1.trans e.symm)

private theorem finite_pair : Finite Pair.{u} :=
  inferInstanceAs (Finite (ULift.{u} WalkingParallelPair))

private theorem finite_pair_hom (i j : Pair.{u}) : Finite (i ⟶ j) :=
  inferInstanceAs (Finite (ULift.{u} (WalkingParallelPairHom (pairObj i) (pairObj j))))

private theorem finite_nerve_parallelPair : (nerve Pair.{u}).Finite := by
  have := finite_pair.{u}
  apply SSet.finite_of_hasDimensionLT _ 2
  intro n hn
  have hnFinite : Finite ((nerve Pair.{u}) _⦋n⦌) := by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact Finite.of_equiv Pair.{u} nerveEquiv.symm
    have (x y : Pair.{u}) : Finite (x ⟶ y) := finite_pair_hom x y
    let g : (Σ (x : Pair.{u}) (y : Pair.{u}), x ⟶ y) → (nerve Pair.{u}) _⦋1⦌ :=
      fun ⟨_, _, f⟩ ↦ ComposableArrows.mk₁ f
    apply Finite.of_surjective g
    intro f
    obtain ⟨x, y, a, ha⟩ := ComposableArrows.mk₁_surjective f
    exact ⟨⟨x, y, a⟩, ha.symm⟩
  exact Finite.of_injective Subtype.val Subtype.val_injective

end ParallelPair

private theorem apex_in_full_of_cone {B C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (bar : simplicialRightCone B ⟶ C) (h : SSet.Subcomplex.range bar ≤ fullSubcategory C P) :
    P (SSet.HomotopyCategory.mk (rightConePoint bar)) := by
  rw [cone_apex]
  exact (mem_fullSubcategory_obj_zero P _).1 (h _ ⟨_, rfl⟩)

private theorem stdSimplex_colimit_with_apex {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ C)
    (hp : SSet.Subcomplex.range p ≤ fullSubcategory C P) :
    ∃ (c : (simplicialUndercategory p) _⦋0⦌), IsInfinityColimit p c ∧
      P (SSet.HomotopyCategory.mk (Apex p c)) := by
  let D := fullSubcategory C P
  let p' := Subcomplex.lift p hp
  obtain ⟨q, hq, hqCol⟩ := exists_isColimitDiagram_stdSimplex n p'
  have hbase : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ (q ≫ D.ι) = p := by
    rw [← Category.assoc, hq, Subcomplex.lift_ι]
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q ≫ D.ι, hbase⟩
  have cbar : (simplicialUndercategoryVertexEquiv p c).val = q ≫ D.ι := by
    simp [c]
  refine ⟨c, ?_, ?_⟩
  · rw [isInfinityColimit_iff_isColimitDiagram, cbar]
    exact isColimitDiagram_postcomp_stdSimplex D.ι n q hqCol
  · rw [← vertex_apex, cbar]
    apply apex_in_full_of_cone P
    rintro d _ ⟨x, rfl⟩
    exact (q.app d x).property

private theorem range_restrict {A B C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {p : B ⟶ C} (h : SSet.Subcomplex.range p ≤ fullSubcategory C P) (f : A ⟶ B) :
    SSet.Subcomplex.range (f ≫ p) ≤ fullSubcategory C P := by
  rintro d _ ⟨x, rfl⟩
  exact h d ⟨f.app d x, rfl⟩

private theorem stable_of_cofinal {A B C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {f : A ⟶ B} (hf : IsCofinal f)
    (hA : StableUnderColimitsOfShape P A) : StableUnderColimitsOfShape P B := by
  intro p hp c hc
  let r : simplicialUndercategory p ⟶ simplicialUndercategory (f ≫ p) :=
    simplicialUndercategoryChange p f (𝟙 C) (by simp)
  have h : r ≫ simplicialUndercategoryProjection (f ≫ p) = simplicialUndercategoryProjection p := calc
    _ = simplicialUndercategoryProjection p ≫ 𝟙 C := simplicialUndercategoryChange_projection p f _ _
    _ = _ := Category.comp_id _
  have hApex : Apex (f ≫ p) (r.app _ c) = Apex p c :=
    congrArg (fun g : simplicialUndercategory p ⟶ C ↦ g.app (op ⦋0⦌) c) h
  exact (congrArg (fun x ↦ P (SSet.HomotopyCategory.mk x)) hApex).mp
    (hA (f ≫ p) (range_restrict P hp f) (r.app _ c)
      ((hf.isInitial_simplicialUndercategoryRestrict_iff p c).1 hc))

open DiagramDecomposition CoequalizerColimitDecomposition

set_option maxHeartbeats 250000 in
private theorem coequalizer_apex_in_full {A K C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (hP : StableUnderColimitsOfShape P CoequalizerShape)
    (i₀ i₁ : A ⟶ K) [Mono i₀] [Mono i₁]
    (hi : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (p : coequalizer i₀ i₁ ⟶ C) (cA : simplicialRightCone A ⟶ C) (cK : simplicialRightCone K ⟶ C)
    (hA : simplicialRightConeDiagram.app A ≫ cA = (i₀ ≫ coequalizer.π i₀ i₁) ≫ p)
    (hK : simplicialRightConeDiagram.app K ≫ cK = coequalizer.π i₀ i₁ ≫ p)
    (hcA : IsColimitDiagram cA) (hcK : IsColimitDiagram cK)
    (hPA : P (SSet.HomotopyCategory.mk (rightConePoint cA)))
    (hPK : P (SSet.HomotopyCategory.mk (rightConePoint cK)))
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    P (SSet.HomotopyCategory.mk (Apex p c)) := by
  obtain ⟨Q, hp, hQA, hQK, hr, _, hapex, hcol⟩ :=
    exists_coequalizer_comparison i₀ i₁ hi p cA cK hA hK hcA hcK
  let j := nerveInclusion (quotientDiagram i₀ i₁)
  let q := j ≫ Q
  let r := simplicialUndercategoryChange (r := p) Q
    (prefixInclusion (quotientDiagram i₀ i₁)) (𝟙 C) (by rw [Category.comp_id, hp])
  let s := simplicialUndercategoryChange (r := q) Q j (𝟙 C) (by rw [Category.comp_id])
  obtain ⟨c', hc'⟩ := trivialKanFibrations_surjective_zero (f := r) hr c
  have hcolQ : IsInfinityColimit q (s.app _ c') := (hcol c').1 (by rwa [hc'])
  have hq : SSet.Subcomplex.range q ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P q
    intro v
    obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective v
    have hv : q.app (op ⦋0⦌) (ComposableArrows.mk₀ k) =
        (coneMap (quotientDiagram i₀ i₁) k ≫ Q).app (op ⦋0⦌)
          (simplicialRightConeVertex ((quotientDiagram i₀ i₁).obj k).left) :=
      parallel_pair_vertex i₀ i₁ Q k
    change P (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) (ComposableArrows.mk₀ k)))
    rw [hv]
    obtain ⟨x⟩ := k
    cases x
    · rw [hQA]
      change P (SSet.HomotopyCategory.mk (cA.app (op ⦋0⦌) (simplicialRightConeVertex A)))
      exact (cone_apex cA) ▸ hPA
    · rw [hQK]
      change P (SSet.HomotopyCategory.mk (cK.app (op ⦋0⦌) (simplicialRightConeVertex K)))
      exact (cone_apex cK) ▸ hPK
  have hEq : Apex p (r.app _ c') = Apex q (s.app _ c') :=
    congrArg (fun g : simplicialUndercategory Q ⟶ C ↦ g.app (op ⦋0⦌) c') hapex
  rw [hc'] at hEq
  rw [hEq]
  exact hP q hq _ hcolQ

private theorem coproduct_colimit_with_apex {C : SSet.{u}} {κ : Cardinal.{v}} [C.Quasicategory]
    (hC : IsKappaClosed C κ) (P : ObjectProperty C.HomotopyCategory)
    (hcoprod : ∀ (I : Type u), HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)))
    {I : Type u} (hI : HasCardinalLT I κ) {B : I → SSet.{u}} (p : ∀ i, B i ⟶ C)
    (c : ∀ i, (simplicialUndercategory (p i)) _⦋0⦌)
    (hc : ∀ i, IsInfinityColimit (p i) (c i))
    (hP : ∀ i, P (SSet.HomotopyCategory.mk (Apex (p i) (c i)))) :
    ∃ (d : (simplicialUndercategory (Sigma.desc p)) _⦋0⦌), IsInfinityColimit (Sigma.desc p) d ∧
      P (SSet.HomotopyCategory.mk (Apex (Sigma.desc p) d)) := by
  let X : I → C _⦋0⦌ := fun i ↦ Apex (p i) (c i)
  have hRange : SSet.Subcomplex.range (discreteDiagram X) ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P (discreteDiagram X)
    intro x
    obtain ⟨⟨i⟩, rfl⟩ := nerveEquiv.symm.surjective x
    change P (SSet.HomotopyCategory.mk
      ((discreteDiagram X).app (op ⦋0⦌) ((Functor.const _).obj ⟨i⟩)))
    rw [discreteDiagram_app_zero]
    exact hP i
  obtain ⟨e, he⟩ := hC.exists_colimit (hasCardinalLT_discreteNerve_nonDegenerate hI)
    (discreteDiagram X)
  have hPe := hcoprod I hI _ hRange e he
  obtain ⟨d, hd, hEq⟩ := (exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff
    p c hc (Apex (discreteDiagram X) e)).2 ⟨e, he, rfl⟩
  refine ⟨d, hd, ?_⟩
  exact ((congrArg (fun x ↦ P (SSet.HomotopyCategory.mk x)) hEq).mpr hPe)

private theorem stable_pushouts_of_coequalizers_coproducts {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (P : ObjectProperty C.HomotopyCategory) (hP : StableUnderColimitsOfShape P CoequalizerShape)
    (hcoprod : ∀ (I : Type u), HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I))) :
    StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}) := by
  let := hC.quasicategory
  let : Mono j₀.{u} := j_mono ⟨false⟩
  let : Mono j₁.{u} := j_mono ⟨true⟩
  apply stable_of_cofinal P (isCofinal_of_isIso hornQuotient.{u}.hom)
  intro q hq c hc
  let a := (j₀.{u} ≫ coequalizer.π j₀.{u} j₁) ≫ q
  obtain ⟨cA, hcA, hPA⟩ := stdSimplex_colimit_with_apex P 0 a (range_restrict P hq _)
  let y := coequalizer.π j₀.{u} j₁ ≫ q
  let p (b : ULift.{u} Bool) : edges.{u} b ⟶ C := Sigma.ι edges b ≫ y
  have E (b : ULift.{u} Bool) := stdSimplex_colimit_with_apex P 1 (p b)
    (range_restrict P (range_restrict P hq _) _)
  choose cB hcB hPB using E
  obtain ⟨d, hd, hPd⟩ := coproduct_colimit_with_apex hC P hcoprod
    (hasCardinalLT_of_finite (ULift.{u} Bool) κ hC.isRegular.aleph0_le) p cB hcB hPB
  have hy : Sigma.desc p = y := by
    apply Sigma.hom_ext
    intro b
    rw [Sigma.ι_comp_desc]
  have hEx :
      ∃ (cK : (simplicialUndercategory y) _⦋0⦌), IsInfinityColimit y cK ∧
        P (SSet.HomotopyCategory.mk (Apex y cK)) := hy ▸ ⟨d, hd, hPd⟩
  obtain ⟨cK, hcK, hPK⟩ := hEx
  refine coequalizer_apex_in_full P hP j₀ j₁ j_disjoint q
    (simplicialUndercategoryVertexEquiv a cA).val (simplicialUndercategoryVertexEquiv y cK).val
    (simplicialUndercategoryVertexEquiv a cA).property
    (simplicialUndercategoryVertexEquiv y cK).property
    ((isInfinityColimit_iff_isColimitDiagram a cA).1 hcA)
    ((isInfinityColimit_iff_isColimitDiagram y cK).1 hcK) ?_ ?_ c hc
  · rwa [vertex_apex]
  · rwa [vertex_apex]

private theorem colimit_iso {B C : SSet.{u}} [C.Quasicategory] (p : B ⟶ C)
    {c d : (simplicialUndercategory p) _⦋0⦌}
    (hc : IsInfinityColimit p c) (hd : IsInfinityColimit p d) :
    Nonempty (SSet.HomotopyCategory.mk c ≅ SSet.HomotopyCategory.mk d) := by
  obtain ⟨hc'⟩ := ((isInfinityColimit_iff_isHInitial p c).1 hc).isInitial_homotopyCategory
  obtain ⟨hd'⟩ := ((isInfinityColimit_iff_isHInitial p d).1 hd).isInitial_homotopyCategory
  exact ⟨hc'.uniqueUpToIso hd'⟩

private theorem colimit_of_iso {B C : SSet.{u}} [C.Quasicategory] (p : B ⟶ C)
    {c d : (simplicialUndercategory p) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk c ≅ SSet.HomotopyCategory.mk d)
    (hc : IsInfinityColimit p c) : IsInfinityColimit p d :=
  (isInfinityColimit_iff_isHInitial p d).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1
      ((isInfinityColimit_iff_isHInitial p c).1 hc))

private theorem stable_of_iso_apex {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (hpoint : StableUnderColimitsOfShape P (Δ[0] : SSet.{u}))
    {x y : C _⦋0⦌} (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : P (SSet.HomotopyCategory.mk x)) : P (SSet.HomotopyCategory.mk y) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let f : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨f, SSet.comp_const _ _⟩
  have hc : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact isColimitDiagram_constPoint x
  have hcx : Apex p c = x := by
    rw [← vertex_apex, Equiv.apply_symm_apply]
    change rightConePoint f = x
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ SSet.const x) = x
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  let π := simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have e' : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk (Apex p c) :=
    e.symm ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hcx.symm)
  let H := (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor
  obtain ⟨g, hg⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (H.map e'.hom)
  let g' : SSet.Edge y (Apex p c) := SSet.Edge.ofTruncated g
  have hg' : SSet.HomotopyCategory.homMk g' = e'.hom := by
    apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory C)).functor.map_injective
    change H.map (SSet.HomotopyCategory.homMk g') = H.map e'.hom
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
    exact hg
  have hgIso : IsIso (SSet.HomotopyCategory.homMk g') := by rw [hg']; infer_instance
  obtain ⟨d, a, hd, _, ha⟩ :=
    exists_equivalence_lift_at_target_of_isLeftFibration π
      (isLeftFibration_simplicialUndercategoryProjection p) g' hgIso
  have hdc := colimit_of_iso p (asIso (SSet.HomotopyCategory.homMk a)).symm hc
  have hr : SSet.Subcomplex.range p ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P p
    intro v
    change P (SSet.HomotopyCategory.mk
      (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x))
    have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
      SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    rw [hId]
    change P (SSet.HomotopyCategory.mk ((C.map (𝟙 (op ⦋0⦌))) x))
    have hmap : C.map (𝟙 (op ⦋0⦌)) = 𝟙 _ := C.map_id _
    rw [hmap]
    exact hx
  exact hd ▸ hpoint p hr d hdc

private theorem ambient_colimit_lifts {B C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (hP : StableUnderColimitsOfShape P B)
    (p : B ⟶ (fullSubcategory C P : SSet.{u}))
    (c : (simplicialUndercategory (p ≫ (fullSubcategory C P).ι)) _⦋0⦌)
    (hc : IsInfinityColimit _ c) :
    ∃ d : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) d = c ∧
        IsInfinityColimit p d := by
  refine exists_isInfinityColimit_of_fullSubcategory P p c hc (hP _ ?_ c hc)
  rintro d _ ⟨x, rfl⟩
  exact (p.app d x).property

private theorem preserves_shape_of_stable {B C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hB : HasCardinalLT B.N κ) (hP : StableUnderColimitsOfShape P B)
    (bar : simplicialRightCone B ⟶ (fullSubcategory C P : SSet.{u}))
    (hbar : IsColimitDiagram bar) : IsColimitDiagram (bar ≫ (fullSubcategory C P).ι) := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ bar
  let e := (simplicialUndercategoryVertexEquiv p).symm ⟨bar, rfl⟩
  have he : IsInfinityColimit p e := hbar
  let F := simplicialUndercategoryPostcomp p i
  obtain ⟨c, hc⟩ := hC.exists_colimit hB (p ≫ i)
  obtain ⟨d, hd, hD⟩ := ambient_colimit_lifts P hP p c hc
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨iso⟩ := colimit_iso p hD he
  have hM : IsInfinityColimit (p ≫ i) (F.app (op ⦋0⦌) d) := hd.symm ▸ hc
  have hE := colimit_of_iso (p ≫ i) ((SSet.mapHomotopyCategory F).mapIso iso) hM
  change IsInfinityColimit (p ≫ i) ((simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) e) at hE
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    Equiv.apply_symm_apply] at hE
  exact hE

private theorem finite_dimensional_stability {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hPush : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}))
    (hCoprod : ∀ I : Type u, HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)))
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (d : ℕ) [K.HasDimensionLT d] :
    StableUnderColimitsOfShape P K := by
  let D := fullSubcategory C P
  let : (D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hHorn : HasCardinalLT (Λ[2, 0] : SSet.{u}).N κ := hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le
  have hDPush : AdmitsPushouts (D : SSet.{u}) := by
    rw [admitsPushouts_iff_exists_isInfinityColimit]
    intro q
    obtain ⟨c, hc⟩ := hC.exists_colimit hHorn (q ≫ D.ι)
    obtain ⟨cD, _, hcD⟩ := ambient_colimit_lifts P hPush q c hc
    exact ⟨cD, hcD⟩
  have hDCoprod : AdmitsKappaSmallCoproducts (D : SSet.{u}) κ := by
    intro I hI X
    let q := discreteDiagram X
    obtain ⟨c, hc⟩ := hC.exists_colimit (hasCardinalLT_discreteNerve_nonDegenerate hI) (q ≫ D.ι)
    obtain ⟨cD, _, hcD⟩ := ambient_colimit_lifts P (hCoprod I hI) q c hc
    exact ⟨cD, hcD⟩
  have hPresPush : PreservesPushouts D.ι := fun c hc ↦ preserves_shape_of_stable P hC hHorn hPush c hc
  have hPresCoprod : PreservesKappaSmallCoproducts D.ι κ := fun I hI c hc ↦
    preserves_shape_of_stable P hC (hasCardinalLT_discreteNerve_nonDegenerate hI) (hCoprod I hI) c hc
  have hPoint : StableUnderColimitsOfShape P (Δ[0] : SSet.{u}) :=
    stable_of_cofinal P (isCofinal_of_isIso (stdZeroIsoNerveDiscretePUnit.{u}).inv)
      (hCoprod PUnit.{u + 1} (hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le))
  intro p hp c hc
  let pD := Subcomplex.lift p hp
  obtain ⟨g, hbase, hcol⟩ :=
    exists_isColimitDiagram_of_admitsKappaSmallCoproducts_of_hasDimensionLT hDPush hDCoprod hK d pD
  have hbase' : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ (g ≫ D.ι) = p := by
    rw [← Category.assoc, hbase, Subcomplex.lift_ι]
  let c' := (simplicialUndercategoryVertexEquiv p).symm ⟨g ≫ D.ι, hbase'⟩
  have hc' : IsInfinityColimit p c' := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
      hDPush hDCoprod hPresPush hPresCoprod hK d g hcol
  have hA : P (SSet.HomotopyCategory.mk (Apex p c')) := by
    rw [← vertex_apex, Equiv.apply_symm_apply]
    exact apex_in_full_of_cone P (g ≫ D.ι) (by
      rintro d _ ⟨z, rfl⟩
      exact (g.app d z).property)
  obtain ⟨e⟩ := colimit_iso p hc' hc
  exact stable_of_iso_apex P hPoint ((SSet.mapHomotopyCategory
    (simplicialUndercategoryProjection p)).mapIso e) hA


private theorem stability_large_cardinal {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hκ : Cardinal.aleph0 < κ)
    (hPush : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}))
    (hCoprod : ∀ I : Type u, HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)))
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) : StableUnderColimitsOfShape P K := by
  intro p hp c hc
  let F := natSkeletalDiagram K
  have hStages (i : ULift.{u} ℕ) :
      ∃ (g : simplicialRightCone (F.obj i).left ⟶ C),
        simplicialRightConeDiagram.app (F.obj i).left ≫ g = (F.obj i).hom ≫ p ∧
        IsColimitDiagram g ∧ P (SSet.HomotopyCategory.mk (rightConePoint g)) := by
    let : (F.obj i).left.HasDimensionLT (i.down + 1) := by
      change ((natSkeleta K i : K.Subcomplex) : SSet.{u}).HasDimensionLT (i.down + 1)
      exact hasDimensionLT_skeleton K _
    have hSmall : HasCardinalLT (F.obj i).left.N κ :=
      LeanFormalizations.Quasicategories.IsKappaSmall.subcomplex hK (natSkeleta K i)
    let pᵢ := (F.obj i).hom ≫ p
    obtain ⟨cᵢ, hcᵢ⟩ := hC.exists_colimit hSmall pᵢ
    let g := simplicialUndercategoryVertexEquiv pᵢ cᵢ
    refine ⟨g.val, g.property, (isInfinityColimit_iff_isColimitDiagram pᵢ cᵢ).1 hcᵢ, ?_⟩
    change P (SSet.HomotopyCategory.mk (rightConePoint (simplicialUndercategoryVertexEquiv pᵢ cᵢ).val))
    rw [vertex_apex]
    exact finite_dimensional_stability P hC hPush hCoprod hSmall (i.down + 1) pᵢ
      (range_restrict P hp _) cᵢ hcᵢ
  choose g hg hgCol hgP using hStages
  obtain ⟨q, hq, hqStage⟩ := exists_decomposition_extension F p g hg hgCol
  let seq := nerveInclusion F ≫ q
  have hSeq : SSet.Subcomplex.range seq ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices P seq
    intro x
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
    change P (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) (vertex F i)))
    rw [← coneMap_vertex F i]
    have hVertex :
        q.app (op ⦋0⦌) ((coneMap F i).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj i).left)) = rightConePoint (g i) := calc
      _ = (coneMap F i ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj i).left) := rfl
      _ = _ := by rw [hqStage, cone_apex]
    rw [hVertex]
    exact hgP i
  obtain ⟨e, he, heCol⟩ := (exists_colimit_at_iff F p q hq
    (fun i ↦ hqStage i ▸ hgCol i) (isRightAnodyne_nerveInclusion_natSkeletalDiagram K) (Apex p c)).1
      ⟨c, rfl, (isInfinityColimit_iff_isHInitial p c).1 hc⟩
  have hSeqStable : StableUnderColimitsOfShape P (nerve (ULift.{u} ℕ)) :=
    stable_of_cofinal P isCofinal_natSpine_ι
      (finite_dimensional_stability P hC hPush hCoprod (hasCardinalLT_natSpine hκ) 2)
  have hA : P (SSet.HomotopyCategory.mk (Apex seq e)) :=
    hSeqStable seq hSeq e ((isInfinityColimit_iff_isHInitial seq e).2 heCol)
  exact (congrArg (fun x ↦ P (SSet.HomotopyCategory.mk x)) he).mp hA


/-- **HTT Proposition 4.4.3.3.** In a `κ`-closed quasicategory, a full subcategory
is stable under all `κ`-small colimits if and only if it is stable under coequalizers
and `κ`-small coproducts. The stability conditions refer to every ambient colimit
cocone of a diagram in the original full subcategory. -/
theorem stableUnderKappaSmallColimits_iff {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (P : ObjectProperty C.HomotopyCategory) :
    (∀ {K : SSet.{u}}, HasCardinalLT K.N κ → StableUnderColimitsOfShape P K) ↔
      StableUnderColimitsOfShape P CoequalizerShape ∧
        ∀ I : Type u, HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)) := by
  let := hC.quasicategory
  constructor
  · intro h
    let : CoequalizerShape.{u}.Finite := finite_nerve_parallelPair
    exact ⟨h (hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le),
      fun I hI ↦ h (hasCardinalLT_discreteNerve_nonDegenerate hI)⟩
  · rintro ⟨hCoeq, hCoprod⟩ K hK
    have hPush := stable_pushouts_of_coequalizers_coproducts hC P hCoeq hCoprod
    rcases le_or_gt κ Cardinal.aleph0 with hκ | hκ
    · let : K.Finite := ⟨(hasCardinalLT_aleph0_iff K.N).1 (hK.of_le hκ)⟩
      obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
      exact finite_dimensional_stability P hC hPush hCoprod hK d
    · exact stability_large_cardinal P hC hκ hPush hCoprod hK

/-- Stability in the apex formulation factors the specified ambient colimit cone
through the same full subcategory, as in HTT Definition 5.1.5.7. -/
theorem StableUnderColimitsOfShape.factors_colimitCone {B C : SSet.{u}}
    {P : ObjectProperty C.HomotopyCategory} (hP : StableUnderColimitsOfShape P B)
    (p : B ⟶ C) (hp : Subcomplex.range p ≤ fullSubcategory C P)
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    ∃ g : simplicialRightCone B ⟶ (fullSubcategory C P : SSet.{u}),
      g ≫ (fullSubcategory C P).ι = (simplicialUndercategoryVertexEquiv p c).val := by
  let bar : simplicialRightCone B ⟶ C := (simplicialUndercategoryVertexEquiv p c).val
  have hBase : simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ bar = p :=
    (simplicialUndercategoryVertexEquiv p c).property
  have hPoint : simplicialJoinInr B (Δ[0] : SSet.{u}) ≫ bar = SSet.const (Apex p c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact vertex_apex p c
  have hRange : Subcomplex.range bar ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory P
    · change Subcomplex.range (simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ bar) ≤ _
      rwa [hBase]
    · change Subcomplex.range (simplicialJoinInr B (Δ[0] : SSet.{u}) ≫ bar) ≤ _
      rw [hPoint]
      apply range_le_fullSubcategory_of_vertices P
      intro v
      have hv : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply stdSimplex.ext
        intro i
        exact Subsingleton.elim (α := Fin 1) _ _
      rw [hv, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
      exact hP p hp c hc
  exact ⟨Subcomplex.lift bar hRange, Subcomplex.lift_ι _ _⟩

end

end HigherToposTheory
