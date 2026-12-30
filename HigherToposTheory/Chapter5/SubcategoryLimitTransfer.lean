module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeOvercategories
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Limits in subcategories determined by their edges

A subcategory of an ∞-category in the sense of HTT §1.2.11 is determined by a set of objects and
a set of morphisms: a simplex belongs to it exactly when its vertices and edges do. Such a
subcomplex `D ⊆ C` is *edge-determined* (`IsEdgeDeterminedSubcomplex`): a map `T ⟶ C` factors
through `D` as soon as each of its edges does.

For an edge-determined subcomplex the limit transfer of HTT Remark 1.2.13.7 (stated there for
full subcategories) holds with one extra hypothesis on edges: a cone in `D` that is a limit in
`C` is a limit in `D` once every edge of `C_{/p}` from a cone in `D` to it has its apex edge in
`D` (`isInfinityLimit_of_isEdgeDeterminedSubcomplex`, `isLimitDiagram_of_isEdgeDeterminedSubcomplex`).
The proof fills boundaries `∂Δ[n] ⟶ D_{/p}` in `C_{/p}`. The filler is a map
`Δ[n] ⋆ K ⟶ C`, and every edge of `Δ[n] ⋆ K` lies in `∂Δ[n] ⋆ K` when `n ≥ 2`
(`exists_edge_joinBoundary_of_two_le`). For `n = 1` the only other edges are the edges of
`Δ[1]`, which the hypothesis covers.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Edges of a join with a standard simplex -/

/-- The map `∂Δ[n] ⋆ K ⟶ Δ[n] ⋆ K`. -/
abbrev joinBoundaryInclusion (n : ℕ) (K : SSet.{u}) :
    simplicialJoin (∂Δ[n] : SSet.{u}) K ⟶ simplicialJoin (Δ[n] : SSet.{u}) K :=
  simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 K)

/-- Every edge of `Δ[n + 1] ⋆ K` lies in `∂Δ[n + 1] ⋆ K` or in `Δ[n + 1]`. -/
theorem exists_edge_joinBoundary_or_inl (n : ℕ) {K : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) K) :
    (∃ e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (∂Δ[n + 1] : SSet.{u}) K,
        e' ≫ joinBoundaryInclusion (n + 1) K = e) ∨
      ∃ e' : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1], e' ≫ simplicialJoinInl _ K = e := by
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, h⟩ | ⟨eY, h⟩ | ⟨x, y, h⟩
  · refine Or.inr ⟨SSet.yonedaEquiv.symm eL, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
  · refine Or.inl ⟨SSet.yonedaEquiv.symm eY ≫ simplicialJoinInr _ K,
      SSet.yonedaEquiv.injective ?_⟩
    rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, h]
  · let x' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨x, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
    refine Or.inl ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.const x' ×ₘ SSet.const y), ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [← h]
    change SSet.yonedaEquiv (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const x' ×ₘ SSet.const y)) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((∂Δ[n + 1]).ι ×ₘ 𝟙 K)) =
      SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const x ×ₘ SSet.const y))
    rw [Category.assoc, ← Functor.map_comp, prod_comp, SSet.const_comp, Category.comp_id]
    rfl

/-- **Join-edge lemma.** For `n ≥ 2`, every edge of `Δ[n] ⋆ K` lies in `∂Δ[n] ⋆ K`. -/
theorem exists_edge_joinBoundary_of_two_le (n : ℕ) {K : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 2] : SSet.{u}) K) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (∂Δ[n + 2] : SSet.{u}) K,
      e' ≫ joinBoundaryInclusion (n + 2) K = e := by
  rcases exists_edge_joinBoundary_or_inl (n + 1) e with h | ⟨e', rfl⟩
  · exact h
  · let s : (∂Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.yonedaEquiv e', by rw [SSet.boundary_obj_eq_univ 1 (n + 2) (by omega)]; trivial⟩
    refine ⟨SSet.yonedaEquiv.symm s ≫ simplicialJoinInl _ K, ?_⟩
    rw [Category.assoc, simplicialJoinInl_naturality, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-! ### Edge-determined subcomplexes -/

/-- A subcomplex `D ⊆ C` is edge-determined if a map into `C` factors through `D` as soon as each
of its edges does. Subcategories in the sense of HTT §1.2.11, cut out by a set of objects and a
set of morphisms, are edge-determined. -/
@[expose] def IsEdgeDeterminedSubcomplex {C : SSet.{u}} (D : C.Subcomplex) : Prop :=
  ∀ {T : SSet.{u}} (χ : T ⟶ C),
    (∀ e : (Δ[1] : SSet.{u}) ⟶ T, Subcomplex.range (e ≫ χ) ≤ D) → Subcomplex.range χ ≤ D

private theorem range_comp_le {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro _ _ ⟨x, rfl⟩
  exact ⟨f.app _ x, rfl⟩

private theorem range_comp_ι_le {C X : SSet.{u}} (D : C.Subcomplex) (f : X ⟶ (D : SSet.{u})) :
    Subcomplex.range (f ≫ D.ι) ≤ D := by
  rintro _ _ ⟨x, rfl⟩
  exact (f.app _ x).property

/-- Postcomposing a vertex of `C_{/p}` postcomposes its extension over `Δ⁰ ⋆ K`. -/
theorem simplicialOvercategoryVertexEquiv_postcomp {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ q)
        ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) c)).val =
      (simplicialOvercategoryVertexEquiv p c).val ≫ q := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]

private theorem prod_comp_id {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (K : SSet.{u}) :
    ((a ≫ b) ×ₘ 𝟙 K) = (a ×ₘ 𝟙 K) ≫ (b ×ₘ 𝟙 K) := by
  rw [prod_comp, Category.comp_id]

private theorem boundaryFirstVertex_ι :
    SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) ≫
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  ext i
  fin_cases i
  rfl

private theorem boundaryLastVertex_ι :
    SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryLastVertex 0) ≫
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι = SSet.stdSimplex.δ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  ext i
  fin_cases i
  rfl

/-- Both vertices of the apex edge of `F : Δ[1] ⋆ K ⟶ C` lie in a subcomplex `D` when the
restrictions of `F` to the two endpoints of `Δ[1]` do. -/
theorem simplicialJoinInl_app_mem_of_endpoints {C K : SSet.{u}} {D : C.Subcomplex}
    (F : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ C)
    (h1 : Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F)
      ≤ D)
    (h0 : Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F)
      ≤ D)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (simplicialJoinInl _ K ≫ F).app (op ⦋0⦌) x ∈ D.obj (op ⦋0⦌) := by
  have key (i : Fin 2)
      (hi : Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 K) ≫ F) ≤ D) :
      (simplicialJoinInl _ K ≫ F).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ i)) ∈
        D.obj (op ⦋0⦌) := by
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, ← simplicialJoinInl_naturality,
      Category.assoc, SSet.yonedaEquiv_comp]
    exact hi _ ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j
  · have hv : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
      ext i; fin_cases i; rfl
    exact hv ▸ key 1 h1
  · have hv : (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
      ext i; fin_cases i; rfl
    exact hv ▸ key 0 h0

/-- **Limit transfer to an edge-determined subcomplex.** Let `D ⊆ C` be edge-determined,
`p : K ⟶ D` and `c` a vertex of `D_{/p}` whose image in `C_{/p}` is a limit of `p` in `C`.
Suppose every edge of `C_{/p}` from a cone in `D` to `c`, given as `F : Δ[1] ⋆ K ⟶ C`, has its
apex edge `Δ[1] ⟶ C` in `D`. Then `c` is a limit of `p` in `D`. -/
theorem isInfinityLimit_of_isEdgeDeterminedSubcomplex {C K : SSet.{u}} {D : C.Subcomplex}
    (hD : IsEdgeDeterminedSubcomplex D) (p : K ⟶ (D : SSet.{u}))
    (c : (simplicialOvercategory p) _⦋0⦌)
    (hc : IsInfinityLimit (p ≫ D.ι) ((simplicialOvercategoryPostcomp p D.ι).app (op ⦋0⦌) c))
    (hedge : ∀ F : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ C,
      simplicialJoinInr _ K ≫ F = p ≫ D.ι →
      Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F)
        ≤ D →
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F =
        (simplicialOvercategoryVertexEquiv p c).val ≫ D.ι →
      Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ D) :
    IsInfinityLimit p c := by
  let Φ := simplicialOvercategoryPostcomp p D.ι
  intro n f hf
  obtain ⟨g, hg⟩ := hc n (f ≫ Φ) (by
    change Φ.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf])
  let G := (simplicialOvercategoryHomEquiv (p ≫ D.ι) _ g).val
  have hGf : joinBoundaryInclusion (n + 1) K ≫ G =
      (simplicialOvercategoryHomEquiv p _ f).val ≫ D.ι := by
    rw [← simplicialOvercategoryHomEquiv_postcomp, ← hg,
      simplicialOvercategoryHomEquiv_naturality]
  have hJ (e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (∂Δ[n + 1] : SSet.{u}) K) :
      Subcomplex.range ((e' ≫ joinBoundaryInclusion (n + 1) K) ≫ G) ≤ D := by
    rw [Category.assoc, hGf, ← Category.assoc]
    exact range_comp_ι_le D _
  have hGD : Subcomplex.range G ≤ D := by
    refine hD G fun e ↦ ?_
    rcases n with _ | n
    · rcases exists_edge_joinBoundary_or_inl 0 e with ⟨e', rfl⟩ | ⟨e', rfl⟩
      · exact hJ e'
      · rw [Category.assoc]
        refine (range_comp_le _ _).trans (hedge G
          (simplicialOvercategoryHomEquiv (p ≫ D.ι) _ g).property ?_ ?_)
        · rw [← boundaryFirstVertex_ι, prod_comp_id, Functor.map_comp,
            Category.assoc, hGf, ← Category.assoc]
          exact range_comp_ι_le D _
        · rw [← boundaryLastVertex_ι, prod_comp_id, Functor.map_comp,
            Category.assoc, hGf, ← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
            simplicialOvercategoryVertexEquiv_apply_val]
          congr 4
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hf]
    · obtain ⟨e', rfl⟩ := exists_edge_joinBoundary_of_two_le n e
      exact hJ e'
  have hGp : simplicialJoinInr _ K ≫ Subcomplex.lift G hGD = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (simplicialOvercategoryHomEquiv (p ≫ D.ι) _ g).property
  refine ⟨(simplicialOvercategoryHomEquiv p _).symm ⟨_, hGp⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  apply (cancel_mono D.ι).1
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc,
    Subcomplex.lift_ι, hGf]

/-- **Limit transfer to an edge-determined subcomplex**, for limit diagrams. A cone
`c : Δ⁰ ⋆ K ⟶ D` that is a limit diagram in `C` is a limit diagram in `D`, provided every
edge of `C_{/p}` from a cone in `D` to `c` has its apex edge in `D`. -/
theorem isLimitDiagram_of_isEdgeDeterminedSubcomplex {C K : SSet.{u}} {D : C.Subcomplex}
    (hD : IsEdgeDeterminedSubcomplex D)
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (D : SSet.{u}))
    (hc : IsLimitDiagram (c ≫ D.ι))
    (hedge : ∀ F : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ C,
      simplicialJoinInr _ K ≫ F = simplicialJoinInr _ K ≫ c ≫ D.ι →
      Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F)
        ≤ D →
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = c ≫ D.ι →
      Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ D) :
    IsLimitDiagram c := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c
  let c₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hval : (simplicialOvercategoryVertexEquiv p c₀).val = c := by
    rw [Equiv.apply_symm_apply]
  refine isInfinityLimit_of_isEdgeDeterminedSubcomplex hD p c₀ ?_ ?_
  · rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_postcomp, hval]
    exact hc
  · intro F hF h1 h0
    rw [hval] at h0
    exact hedge F (hF.trans (Category.assoc _ _ _)) h1 h0

/-! ### Uniqueness of limits under a map into a quasicategory -/

/-- In a simplicial set, a vertex is final exactly when it is initial in the opposite. -/
theorem isFinal_iff_isInitial_op {Y : SSet.{u}} (y : Y _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal Y y ↔
      LeanFormalizations.Quasicategories.IsInitial Y.op (SSet.opObjEquiv.symm y) :=
  ⟨LeanFormalizations.Quasicategories.isInitial_op_of_isFinal,
    fun h ↦ LeanFormalizations.Quasicategories.IsFinal.map_iso h
      (SSet.opFunctorCompOpFunctorIso.app Y)⟩

/-- The dual of `isInitial_app_iff_of_isInitial`. Let `f : X ⟶ Y` be a map into a
quasicategory and `a`, `b` final vertices of `X`. Then `f a` is final in `Y` exactly when `f b`
is. -/
theorem isFinal_app_iff_of_isFinal {X Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y)
    {a b : X _⦋0⦌} (ha : LeanFormalizations.Quasicategories.IsFinal X a)
    (hb : LeanFormalizations.Quasicategories.IsFinal X b) :
    LeanFormalizations.Quasicategories.IsFinal Y (f.app (op ⦋0⦌) a) ↔
      LeanFormalizations.Quasicategories.IsFinal Y (f.app (op ⦋0⦌) b) := by
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
  exact isInitial_app_iff_of_isInitial (SSet.opFunctor.map f)
    (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal ha)
    (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal hb)

/-- **Limits in a subcomplex go to limits once one does.** Let `D ⊆ C` with `C` a
quasicategory, and let `q`, `c : Δ⁰ ⋆ K ⟶ D` be limit diagrams in `D` of the same diagram.
If `c` is a limit diagram in `C`, so is `q`. Both are final in `D_{/p}`, so they are joined by
an invertible edge, whose image in the quasicategory `C_{/p}` is an invertible edge into a final
vertex. -/
theorem isLimitDiagram_comp_ι_of_isLimitDiagram {C K : SSet.{u}} [C.Quasicategory]
    {D : C.Subcomplex} (q c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (D : SSet.{u}))
    (hqc : simplicialJoinInr _ K ≫ q = simplicialJoinInr _ K ≫ c) (hq : IsLimitDiagram q)
    (hc : IsLimitDiagram c) (hcC : IsLimitDiagram (c ≫ D.ι)) :
    IsLimitDiagram (q ≫ D.ι) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c
  let : (simplicialOvercategory (p ≫ D.ι)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let q₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hqc⟩
  let c₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hq₀ : (simplicialOvercategoryVertexEquiv p q₀).val = q := by
    rw [Equiv.apply_symm_apply]
  have hc₀ : (simplicialOvercategoryVertexEquiv p c₀).val = c := by
    rw [Equiv.apply_symm_apply]
  have hq' : IsInfinityLimit p q₀ := by
    rw [isInfinityLimit_iff_isLimitDiagram, hq₀]
    exact hq
  have hc' : IsInfinityLimit p c₀ := by
    rw [isInfinityLimit_iff_isLimitDiagram, hc₀]
    exact hc
  have key := isFinal_app_iff_of_isFinal (simplicialOvercategoryPostcomp p D.ι) hq' hc'
  have hcC' : IsInfinityLimit (p ≫ D.ι)
      ((simplicialOvercategoryPostcomp p D.ι).app (op ⦋0⦌) c₀) := by
    rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_postcomp, hc₀]
    exact hcC
  have hqC := key.2 hcC'
  change IsInfinityLimit (p ≫ D.ι) _ at hqC
  rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_postcomp, hq₀]
    at hqC
  exact hqC

end

end HigherToposTheory
