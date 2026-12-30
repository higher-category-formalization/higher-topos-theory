module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Examples and Negative Controls for HTT Proposition 6.3.6.4

This file exercises the exported theorems of `HigherToposTheory.Chapter6.EtalePropositionComplete`
on concrete ∞-topoi and geometric morphisms:

1. **Part (1) — Non-equivalence étale witness (`exists_isEtale_not_isIso_mem_rTopAlgebraicEdges`)**:
   The slice geometric morphism `π : 𝒮_{/twoPoints} ⟶ 𝒮` over the discrete two-point space
   `AlgebraicGeometricMorphisms.twoPoints` is étale (`π.IsEtale`), not an equivalence in `RTop`
   (`¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge π))))`), belongs to
   `rTopEt`, and therefore belongs to `rTopAlgebraicEdges` via `proposition_6_3_6_4.1` and
   `mem_rTopAlgebraicEdges_of_mem_rTopEt`.
2. **Part (2) — Non-constant filtered limit diagram (`exists_nonconstant_filtered_limit_algebraic`)**:
   Over the non-discrete filtered ∞-category `C = nerve (ULift (Fin 2))` (`IsFiltered C`), we
   construct a non-constant limit diagram `q : Δ⁰ ⋆ Cᵒᵖ ⟶ Fun(Δ¹, rTop)` whose two diagram
   vertices in `Cᵒᵖ` are the non-equivalence étale morphism `π : 𝒮_{/twoPoints} ⟶ 𝒮` and the
   degenerate identity morphism `id_𝒮 : 𝒮 ⟶ 𝒮` (proved distinct: one is not an isomorphism in
   `h(RTop)` and the other is). Both diagram vertices lie in `rTopAlgebraicEdges`, so
   `proposition_6_3_6_4.2`, `mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram`,
   `mem_rTopAlgebraicEdges_of_isLimitDiagram`, and `isAlgebraic_of_isLimitDiagram` apply to `q`,
   and `isLimitDiagram_arrowEndpoint_zero` / `isLimitDiagram_arrowEndpoint_one_of_exists_isInitial`
   (using `isInitial_trivialToposRTopVertex`) verify limit preservation at both endpoints.
3. **Satisfiability witness and negative controls
   (`exists_fullyFaithfulInverseImage_not_algebraic_and_limit_control`)**:
   The geometric morphism `f : Fun(Δ¹, 𝒮) ⟶ 𝒮` (`Diagrams 1 ⟶ Diagrams 0`) whose inverse image
   sends a space `K` to `id_K` (`constant`) satisfies:
   * `geometricMorphismEdge f ∈ rTopFullyFaithfulInverseImageEdges` (satisfiability witness for
     `rTopFullyFaithfulInverseImageEdges`),
   * `IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (edgeOp (geometricMorphismEdge f))))`
     (via `isMonomorphism_edgeOp_of_mem_rTopFullyFaithfulInverseImageEdges`),
   * `geometricMorphismEdge f ∉ rTopAlgebraicEdges` and
     `∃ g ∈ rTopFullyFaithfulInverseImageEdges, ¬ IsOrthogonal g (geometricMorphismEdge f)`
     (via `rTopAlgebraicEdges_eq_rightOrthogonal`), while `IsOrthogonal (geometricMorphismEdge f)
     (geometricMorphismEdge π)` holds for the étale slice morphism `π` above (via
     `isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges`), and
   * the constant cone over the filtered ∞-category `nerve (ULift (Fin 1))` at
     `geometricMorphismEdge f` is a limit diagram in `Fun(Δ¹, rTop)` whose limit edge does NOT lie
     in `rTopAlgebraicEdges` — confirming that the vertex-algebraicity hypothesis in
     `proposition_6_3_6_4.2` cannot be dropped.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.Examples.EtalePropositionComplete

noncomputable section

/-! ### Part 1: Non-equivalence étale witness for HTT Proposition 6.3.6.4(1) -/

/-- The slice projection `π : 𝒮_{/twoPoints} ⟶ 𝒮` is an étale geometric morphism which is not
an equivalence in `rTop.{u}`, lies in `rTopEt.{u}`, and satisfies both `π.IsAlgebraic`
(via `proposition_6_3_6_4.1`) and `geometricMorphismEdge π ∈ rTopAlgebraicEdges.{u}`
(via `mem_rTopAlgebraicEdges_of_mem_rTopEt`). -/
theorem exists_isEtale_not_isIso_mem_rTopAlgebraicEdges :
    ∃ π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const AlgebraicGeometricMorphisms.twoPoints.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      spaces.{u},
      π.IsEtale ∧
      π.IsAlgebraic ∧
      SSet.yonedaEquiv (geometricMorphismEdge π) ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      geometricMorphismEdge π ∈ rTopAlgebraicEdges.{u} ∧
      ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge π)))) := by
  let S := AlgebraicGeometricMorphisms.twoPoints.{u}
  obtain ⟨π, hπ, hE⟩ := isInfinityTopos_spaces.exists_isEtale_slice S
  have hAlg : π.IsAlgebraic := proposition_6_3_6_4.{u}.1 π hE
  have hEt : SSet.yonedaEquiv (geometricMorphismEdge π) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    (geometricMorphismEdge_mem_rTopEt_iff π).2 hE
  have hMem : geometricMorphismEdge π ∈ rTopAlgebraicEdges.{u} :=
    mem_rTopAlgebraicEdges_of_mem_rTopEt hEt
  refine ⟨π, hE, hAlg, hEt, hMem, fun hIso ↦ ?_⟩
  have hNotEss : ¬ (mapHomotopyCategory π.inverseImage).EssSurj := by
    intro hEss
    have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
    have := quasicategory_simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    obtain ⟨adj⟩ := hπ.nonempty_adjunction
    obtain ⟨K, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk (inclusionVertex.{u} true))
    have hs (b : Bool) : (mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const S))).obj (HomotopyCategory.mk (inclusionVertex.{u} b)) =
        HomotopyCategory.mk point :=
      congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex _)
    exact (isEmpty_hom_inclusionVertex (a := false) (b := true) (by decide)).false
      (adj.homEquiv _ _ (eqToHom ((hs false).trans (hs true).symm) ≫
        (adj.homEquiv _ _).symm i.inv) ≫ i.hom)
  have hCat : categoricalEquivalences π.pushforward := by
    have hc := (isIso_homMk_rTop_iff _).1 hIso
    obtain ⟨h₁, h₀, hp⟩ := edgeFunctor_geometricMorphismEdge π
    have key (s : (largeCatInfinity.{u}) _⦋1⦌)
        (hs : s = SSet.yonedaEquiv (geometricMorphismEdge π ≫ rTop.ι))
        (h : categoricalEquivalences (edgeFunctor s)) : categoricalEquivalences π.pushforward := by
      subst hs
      rw [hp] at h
      have hEq : ∀ {X X' Y Y' : SSet.{u + 1}} (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y},
          categoricalEquivalences (eqToHom hX ≫ f ≫ eqToHom hY) → categoricalEquivalences f := by
        rintro _ _ _ _ rfl rfl _ h'
        rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
      exact hEq _ _ h
    exact key _ (by rw [SSet.yonedaEquiv_comp]; rfl) hc
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  obtain ⟨adj'⟩ := π.adjunction.nonempty_adjunction
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hCat).isEquivalence_mapHomotopyCategory
  have := adj'.isEquivalence_left_of_isEquivalence_right
  exact hNotEss inferInstance

/-! ### Part 2: Non-constant filtered limit diagram for HTT Proposition 6.3.6.4(2) -/

/-- The finite directed poset `{0 < 1}` lifted to universe `u` is filtered. -/
private instance isFiltered_uliftFin2 : CategoryTheory.IsFiltered (ULift.{u} (Fin 2)) where
  nonempty := ⟨⟨1⟩⟩
  cocone_objs _ _ := ⟨⟨1⟩, homOfLE (ULift.up_le.2 (Fin.le_last _)),
    homOfLE (ULift.up_le.2 (Fin.le_last _)), trivial⟩
  cocone_maps _ _ _ _ := ⟨⟨1⟩, homOfLE (ULift.up_le.2 (Fin.le_last _)), Subsingleton.elim _ _⟩

/-- The finite directed poset `{0}` lifted to universe `u` is filtered. -/
private instance isFiltered_uliftFin1 : CategoryTheory.IsFiltered (ULift.{u} (Fin 1)) where
  nonempty := ⟨⟨0⟩⟩
  cocone_objs _ _ := ⟨⟨0⟩, homOfLE (ULift.up_le.2 (Fin.le_last _)),
    homOfLE (ULift.up_le.2 (Fin.le_last _)), trivial⟩
  cocone_maps _ _ _ _ := ⟨⟨0⟩, homOfLE (ULift.up_le.2 (Fin.le_last _)), Subsingleton.elim _ _⟩

/-- Pointwise `max : Δ¹ × Δ¹ ⟶ Δ¹`, which restricts at `s = 0` to `id_{Δ¹}` and at `s = 1`
to the constant map at vertex `1`. -/
private def arrowCollapse : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ max ((stdSimplex.objEquiv p.1).toOrderHom i)
          ((stdSimplex.objEquiv p.2).toOrderHom i),
       fun _ _ hij ↦ max_le_max ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := rfl

private theorem yonedaEquiv_const_one {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) =
      X.map (SimplexCategory.σ (0 : Fin 1)).op v := by
  have hc : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.const (X := (Δ[0] : SSet.{u})) v :=
    (SSet.comp_const _ _).symm
  rw [hc, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

private theorem const_mem_rTopAlgebraicEdges (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) ∈
      rTopAlgebraicEdges.{u} := by
  refine mem_rTopAlgebraicEdges_of_mem_rTopEt ?_
  rw [yonedaEquiv_const_one]
  exact rTopEt.{u}.map _ (mem_rTopEt_vertex v)

private theorem isIso_homMk_const_edge (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))))) := by
  have h1 : (rTop.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  have h0 : (rTop.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  have hedge : SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) =
      (Edge.id v).edge :=
    yonedaEquiv_const_one v
  have key : ∀ {a b : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge a b) (ha : a = v) (hb : b = v),
      e.edge = (Edge.id v).edge → IsIso (homMk e) := by
    intro a b e ha hb he
    subst ha hb
    obtain rfl : e = Edge.id _ := Edge.ext he
    rw [HomotopyCategory.homMk_id]
    infer_instance
  exact key _ h1 h0 hedge

private abbrev fin2OpIso : (nerve (ULift.{u} (Fin 2))).op ≅ (Δ[1] : SSet.{u}) :=
  SSet.opFunctor.mapIso (stdSimplex.isoNerve.{u} 1).symm ≪≫ stdSimplex.opIso.{u} ⦋1⦌

private abbrev fin2JoinIso :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≅ (Δ[2] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (Δ[0] : SSet.{u})) fin2OpIso.{u}) ≪≫
    simplicialJoinStdIso 0 1

/-- Generic limit cone `Δ⁰ ⋆ (nerve (ULift (Fin 2)))ᵒᵖ ⟶ Fun(Δ¹, X)` sending the cone point and
the initial vertex to an edge `e : Δ¹ ⟶ X`, and the other vertex to the degenerate edge at
`edgeTarget e`. -/
private def twoStepArrowCone {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ⟶
      (ihom (Δ[1] : SSet.{u})).obj X :=
  fin2JoinIso.hom ≫ stdSimplex.σ (0 : Fin 2) ≫ curry (arrowCollapse.{u} ≫ e)

private theorem arrowCollapse_curry_eval {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    edgeOfArrowVertex ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) x) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ arrowCollapse.{u} ≫ e := by
  have hsymm : SSet.yonedaEquiv.symm ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ curry (arrowCollapse.{u} ≫ e) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  dsimp only [edgeOfArrowVertex]
  rw [hsymm, ← curry_natural_left, uncurry_curry, ← Category.assoc]
  have hpt : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [← Category.assoc, hpt, Category.assoc]

private theorem arrowCollapse_curry_zero {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOfArrowVertex ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      e := by
  rw [arrowCollapse_curry_eval, ← Category.assoc]
  have hcomp : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      arrowCollapse.{u} = 𝟙 (Δ[1] : SSet.{u}) := by
    ext n a
    apply stdSimplex.objEquiv.injective
    ext k
    exact congrArg Fin.val (max_eq_left (Fin.zero_le ((stdSimplex.objEquiv a).toOrderHom k)))
  rw [hcomp, Category.id_comp]

private theorem arrowCollapse_curry_one {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOfArrowVertex ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      SSet.const (edgeTarget e) := by
  rw [arrowCollapse_curry_eval, ← Category.assoc]
  have hcomp : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      arrowCollapse.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    ext n a
    apply stdSimplex.objEquiv.injective
    ext k
    exact congrArg Fin.val (max_eq_right (Fin.le_last ((stdSimplex.objEquiv a).toOrderHom k)))
  rw [hcomp, SSet.const_comp]

private theorem twoStepArrowCone_inl {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫ twoStepArrowCone e =
      stdSimplex.δ (1 : Fin 2) ≫ curry (arrowCollapse.{u} ≫ e) := by
  have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
      fin2JoinIso.{u}.hom =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ (simplicialJoinStdIso 0 1).hom := by
    simp only [fin2JoinIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
      fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.assoc, h0, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext k; fin_cases k; rfl
  calc simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫ twoStepArrowCone e
      = (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
          fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2)) ≫ curry (arrowCollapse.{u} ≫ e) := by
        simp only [twoStepArrowCone, Category.assoc]
    _ = stdSimplex.δ (1 : Fin 2) ≫ curry (arrowCollapse.{u} ≫ e) := by rw [h1]

private theorem twoStepArrowCone_inr {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫ twoStepArrowCone e =
      fin2OpIso.{u}.hom ≫ curry (arrowCollapse.{u} ≫ e) := by
  have h0 : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
      fin2JoinIso.{u}.hom =
      fin2OpIso.{u}.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        (simplicialJoinStdIso 0 1).hom := by
    simp only [fin2JoinIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
      fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2) = fin2OpIso.{u}.hom := by
    rw [← Category.assoc, h0, Category.assoc, Category.assoc]
    have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      ext k; fin_cases k <;> rfl
    rw [h2, Category.comp_id]
  calc simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫ twoStepArrowCone e
      = (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op ≫
          fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2)) ≫ curry (arrowCollapse.{u} ≫ e) := by
        simp only [twoStepArrowCone, Category.assoc]
    _ = fin2OpIso.{u}.hom ≫ curry (arrowCollapse.{u} ≫ e) := by rw [h1]

private theorem isLimitDiagram_twoStepArrowCone {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLimitDiagram (twoStepArrowCone e) := by
  let C : SSet.{u} := nerve (ULift.{u} (Fin 2))
  let g : (Δ[0] : SSet.{u}) ⟶ C.op := stdSimplex.δ (1 : Fin 2) ≫ fin2OpIso.{u}.inv
  have hgCof : IsCofinal (SSet.opFunctor.map g) := by
    let e0 : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso.{u} ⦋0⦌).symm
    let e1 : (Δ[1] : SSet.{u}) ≅ C.op.op :=
      (stdSimplex.isoNerve.{u} 1) ≪≫ (SSet.opFunctorCompOpFunctorIso.app C).symm
    have hfac : e0.hom ≫ SSet.opFunctor.map g = stdSimplex.δ (0 : Fin 2) ≫ e1.hom := by
      simp only [g, fin2OpIso, e0, e1, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        Functor.mapIso_inv]
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc]
      have hδ : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
          SSet.opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv =
          stdSimplex.δ (0 : Fin 2) ≫ (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).inv := by
        apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom).1
        rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [Category.assoc, reassoc_of% hδ]
      congr 1
    have hcomp : IsCofinal (e0.hom ≫ SSet.opFunctor.map g) := by
      rw [hfac]
      exact (isCofinal_comp_iff isCofinal_terminalEndpoint e1.hom).2 (isCofinal_of_isIso e1.hom)
    exact (isCofinal_comp_iff (isCofinal_of_isIso e0.hom) (SSet.opFunctor.map g)).1 hcomp
  refine (isLimitDiagram_restrict_iff_of_op_cofinal hgCof (twoStepArrowCone e)).2 ?_
  have hmap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫
      fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    have hcomp : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ fin2JoinIso.{u}.hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom := by
      simp only [fin2JoinIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
      rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
      congr 2
      apply Prod.ext
      · exact Category.id_comp _
      · show (stdSimplex.δ (1 : Fin 2) ≫ fin2OpIso.{u}.inv) ≫ fin2OpIso.{u}.hom =
          stdSimplex.δ (1 : Fin 2)
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hcomp]
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    have hnat := simplicialJoinStdIso_naturality (p := 0) (q := 0) (p' := 0) (q' := 1)
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    change (simplicialJoinStdIso 0 0).inv ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
          (simplicialJoinStdIso 0 1).hom) ≫ stdSimplex.σ (0 : Fin 2) = _
    rw [hnat, ← Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext k; fin_cases k <;> rfl
  have hconst : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ twoStepArrowCone e =
      SSet.const ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    calc simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ twoStepArrowCone e
        = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫
            fin2JoinIso.{u}.hom ≫ stdSimplex.σ (0 : Fin 2)) ≫ curry (arrowCollapse.{u} ≫ e) := by
          simp only [twoStepArrowCone, Category.assoc]
      _ = SSet.const ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) := by
          rw [hmap, SSet.const_comp]
  rw [hconst]
  exact isLimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _

private theorem twoStepArrowCone_inl_vertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOfArrowVertex ((twoStepArrowCone e).app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) = e := by
  have h1 : (twoStepArrowCone e).app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) =
      (curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twoStepArrowCone_inl]
    rfl
  have h0 : (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [h1, h0, arrowCollapse_curry_zero]

private theorem twoStepArrowCone_inr_vertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (α : (nerve (ULift.{u} (Fin 2))).op _⦋0⦌) :
    edgeOfArrowVertex ((twoStepArrowCone e).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌) α)) = e ∨
      edgeOfArrowVertex ((twoStepArrowCone e).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌) α)) =
        SSet.const (edgeTarget e) := by
  have hα : (twoStepArrowCone e).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌) α) =
      (curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (fin2OpIso.{u}.hom.app (op ⦋0⦌) α) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twoStepArrowCone_inr]
    rfl
  rw [hα]
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (fin2OpIso.{u}.hom.app (op ⦋0⦌) α)
  rw [← hi]
  fin_cases i
  · exact Or.inl (arrowCollapse_curry_zero e)
  · exact Or.inr (arrowCollapse_curry_one e)

private theorem twoStepArrowCone_inr_zero {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOfArrowVertex ((twoStepArrowCone e).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
          (fin2OpIso.{u}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) = e := by
  have hα : (twoStepArrowCone e).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
        (fin2OpIso.{u}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
      (curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twoStepArrowCone_inr]
    exact congrArg ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌))
      (Iso.inv_hom_id_app_apply fin2OpIso.{u} (op ⦋0⦌) _)
  rw [hα, arrowCollapse_curry_zero]

private theorem twoStepArrowCone_inr_one {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeOfArrowVertex ((twoStepArrowCone e).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
          (fin2OpIso.{u}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) =
      SSet.const (edgeTarget e) := by
  have hα : (twoStepArrowCone e).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (ULift.{u} (Fin 2))).op).app (op ⦋0⦌)
        (fin2OpIso.{u}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
      (curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twoStepArrowCone_inr]
    exact congrArg ((curry (arrowCollapse.{u} ≫ e)).app (op ⦋0⦌))
      (Iso.inv_hom_id_app_apply fin2OpIso.{u} (op ⦋0⦌) _)
  rw [hα, arrowCollapse_curry_one]

/-- **Non-constant filtered limit witness for HTT Proposition 6.3.6.4(2).**
Over the non-discrete filtered ∞-category `C = nerve (ULift (Fin 2))`, there is a limit diagram
`q : Δ⁰ ⋆ Cᵒᵖ ⟶ Fun(Δ¹, rTop.{u})` whose two diagram vertices are distinct
(`q(inr α₀) ≠ q(inr α₁)` — specifically, the non-equivalence étale morphism
`π : 𝒮_{/twoPoints} ⟶ 𝒮` and the identity `id_𝒮 : 𝒮 ⟶ 𝒮`), both diagram vertices lie in
`rTopAlgebraicEdges.{u}`, the limit edge lies in `rTopAlgebraicEdges.{u}` (via
`proposition_6_3_6_4.2` and `mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram`) with
`π.IsAlgebraic` (via `isAlgebraic_of_isLimitDiagram`), and both arrow-endpoint projections
`q ≫ arrowEndpoint _ 0` and `q ≫ arrowEndpoint _ 1` are limit diagrams in `rTop.{u}`
(via `isLimitDiagram_arrowEndpoint_zero` and `isLimitDiagram_arrowEndpoint_one_of_exists_isInitial`
using `isInitial_trivialToposRTopVertex`). -/
theorem exists_nonconstant_filtered_limit_algebraic :
    let C : SSet.{u + 2} := nerve (ULift.{u + 2} (Fin 2))
    IsFiltered C ∧
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 2}) C.op ⟶
        (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}))
      (α₀ α₁ : C.op _⦋0⦌),
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α₀) ≠
        q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α₁) ∧
      (∀ α : C.op _⦋0⦌,
        edgeOfArrowVertex (q.app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α)) ∈
          rTopAlgebraicEdges.{u}) ∧
      edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) ∈
        rTopAlgebraicEdges.{u} ∧
      IsLimitDiagram (q ≫ LeanFormalizations.Quasicategories.arrowEndpoint _ 0) ∧
      IsLimitDiagram (q ≫ LeanFormalizations.Quasicategories.arrowEndpoint _ 1) := by
  intro C
  have hFilt : IsFiltered C := (isFiltered_nerve_iff_ordinary (C := ULift.{u + 2} (Fin 2))).2
    inferInstance
  obtain ⟨π, -, -, -, hπMem, hπNotIso⟩ := exists_isEtale_not_isIso_mem_rTopAlgebraicEdges.{u}
  let eπ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := geometricMorphismEdge π
  let q := twoStepArrowCone eπ
  have hqLim : IsLimitDiagram q := isLimitDiagram_twoStepArrowCone eπ
  have hAllAlg : ∀ α : C.op _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α)) ∈
        rTopAlgebraicEdges.{u} := by
    intro α
    rcases twoStepArrowCone_inr_vertex eπ α with h | h
    · exact h.symm ▸ hπMem
    · exact h.symm ▸ const_mem_rTopAlgebraicEdges _
  have hLimAlg := proposition_6_3_6_4.{u}.2 hFilt hqLim hAllAlg
  have _ := mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram hFilt hqLim hAllAlg
  have _ := mem_rTopAlgebraicEdges_of_isLimitDiagram hqLim hAllAlg
  have _ : π.IsAlgebraic := isAlgebraic_of_isLimitDiagram hqLim hAllAlg π
    (twoStepArrowCone_inl_vertex eπ).symm
  let α₀ : C.op _⦋0⦌ := fin2OpIso.{u + 2}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let α₁ : C.op _⦋0⦌ := fin2OpIso.{u + 2}.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hNe : q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α₀) ≠
      q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α₁) := by
    intro hEq
    have hE : eπ = SSet.const (edgeTarget eπ) :=
      (twoStepArrowCone_inr_zero eπ).symm.trans
        ((congrArg edgeOfArrowVertex hEq).trans (twoStepArrowCone_inr_one eπ))
    have hIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eπ))) := by
      rw [hE]
      exact isIso_homMk_const_edge _
    exact hπNotIso hIso
  exact ⟨hFilt, q, α₀, α₁, hqLim, hNe, hAllAlg, hLimAlg,
    isLimitDiagram_arrowEndpoint_zero hqLim,
    isLimitDiagram_arrowEndpoint_one_of_exists_isInitial
      ⟨trivialToposRTopVertex.{u}, isInitial_trivialToposRTopVertex.{u}⟩ hqLim⟩

/-! ### Part 3: Satisfiability witness and negative control -/

/-- **Satisfiability witness for `rTopFullyFaithfulInverseImageEdges` and negative control for
HTT Proposition 6.3.6.4(2) and orthogonality.**
The geometric morphism `f : Diagrams 1 ⟶ Diagrams 0` whose inverse image is `constant` (sending a
space `K` to `id_K`) has a fully faithful inverse image (`geometricMorphismEdge f ∈
rTopFullyFaithfulInverseImageEdges`), so its opposite is a monomorphism in `rTop.{u}.op`, yet `f`
is NOT algebraic (`geometricMorphismEdge f ∉ rTopAlgebraicEdges`), fails right orthogonality
against some `g ∈ rTopFullyFaithfulInverseImageEdges` (via `rTopAlgebraicEdges_eq_rightOrthogonal`)
while being left orthogonal to the étale slice morphism `π` above (via
`isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges`), and the
constant limit diagram at `geometricMorphismEdge f` over the filtered ∞-category
`nerve (ULift (Fin 1))` has a non-algebraic limit — proving the vertex-algebraicity hypothesis in
`proposition_6_3_6_4.2` cannot be dropped. -/
theorem exists_fullyFaithfulInverseImage_not_algebraic_and_limit_control :
    let C₀ : SSet.{u + 2} := nerve (ULift.{u + 2} (Fin 1))
    IsFiltered C₀ ∧
    ∃ (f : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) (Diagrams.{u} 0))
      (q : simplicialJoin (Δ[0] : SSet.{u + 2}) C₀.op ⟶
        (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})),
      geometricMorphismEdge f ∈ rTopFullyFaithfulInverseImageEdges.{u} ∧
      (let _ : (rTop.{u} : SSet.{u + 2}).op.Quasicategory :=
          LeanFormalizations.Quasicategories.quasicategory_op;
        IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (edgeOp (geometricMorphismEdge f))))) ∧
      geometricMorphismEdge f ∉ rTopAlgebraicEdges.{u} ∧
      (∃ g ∈ rTopFullyFaithfulInverseImageEdges.{u}, ¬ IsOrthogonal g (geometricMorphismEdge f)) ∧
      (∃ h ∈ rTopAlgebraicEdges.{u}, IsOrthogonal (geometricMorphismEdge f) h) ∧
      IsLimitDiagram q ∧
      edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) C₀.op).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) ∉
        rTopAlgebraicEdges.{u} := by
  intro C₀
  have hFilt : IsFiltered C₀ := (isFiltered_nerve_iff_ordinary (C := ULift.{u + 2} (Fin 1))).2
    inferInstance
  obtain ⟨f, hfConst, hfNotAlg⟩ := exists_not_isAlgebraic.{u}
  have hfFF : SimplicialMap.IsFullyFaithful f.inverseImage := by
    rw [hfConst]
    exact isFullyFaithful_constant.{u}
  have hfMemFF : geometricMorphismEdge f ∈ rTopFullyFaithfulInverseImageEdges.{u} :=
    (geometricMorphismEdge_mem_rTopFullyFaithfulInverseImageEdges_iff f).2 hfFF
  have hfNotMemAlg : geometricMorphismEdge f ∉ rTopAlgebraicEdges.{u} := fun h ↦
    hfNotAlg ((geometricMorphismEdge_mem_rTopAlgebraicEdges_iff f).1 h)
  have hfNotOrth : ∃ g ∈ rTopFullyFaithfulInverseImageEdges.{u},
      ¬ IsOrthogonal g (geometricMorphismEdge f) := by
    by_contra hAll
    push Not at hAll
    exact hfNotMemAlg (rTopAlgebraicEdges_eq_rightOrthogonal.{u}.symm ▸ hAll)
  obtain ⟨π, -, -, -, hπMem, -⟩ := exists_isEtale_not_isIso_mem_rTopAlgebraicEdges.{u}
  have hfOrthPi : ∃ h ∈ rTopAlgebraicEdges.{u}, IsOrthogonal (geometricMorphismEdge f) h :=
    ⟨geometricMorphismEdge π, hπMem,
      isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges hfMemFF hπMem⟩
  -- Constant limit cone over `C₀.op ≅ Δ[0]` at the vertex representing `geometricMorphismEdge f`.
  let vF : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})) _⦋0⦌ :=
    (arrowVertexEquiv (rTop.{u} : SSet.{u + 2})).symm (geometricMorphismEdge f)
  let q : simplicialJoin (Δ[0] : SSet.{u + 2}) C₀.op ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}) :=
    SSet.const vF
  have hWC : IsWeaklyContractible C₀.op := by
    let e0 : C₀.op ≅ (Δ[0] : SSet.{u + 2}) :=
      SSet.opFunctor.mapIso (stdSimplex.isoNerve.{u + 2} 0).symm ≪≫ stdSimplex.opIso.{u + 2} ⦋0⦌
    exact (isWeaklyContractible_iff_of_iso e0).2 (isWeaklyContractible_stdSimplex ⦋0⦌)
  have hqLim : IsLimitDiagram q := isLimitDiagram_const_of_isWeaklyContractible hWC vF
  have hqCone : edgeOfArrowVertex (q.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) C₀.op).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) = geometricMorphismEdge f :=
    (arrowVertexEquiv (rTop.{u} : SSet.{u + 2})).apply_symm_apply (geometricMorphismEdge f)
  exact ⟨hFilt, f, q, hfMemFF,
    isMonomorphism_edgeOp_of_mem_rTopFullyFaithfulInverseImageEdges hfMemFF,
    hfNotMemAlg, hfNotOrth, hfOrthPi, hqLim, hqCone.symm ▸ hfNotMemAlg⟩

end

end HigherToposTheory.Examples.EtalePropositionComplete
