module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Positive and negative witnesses for `LTop^ét ⊆ LTop` and `RTop^ét ≃ (LTop^ét)ᵒᵖ` (HTT Remark 6.3.5.3)

Concrete witnesses exercising `HigherToposTheory.Chapter6.LTopEtaleDuality` at arbitrary universe
level `u`:

1. **Positive moving witness (`𝒮_{/twoPoints} ⟶ 𝒮`)**:
   the slice geometric morphism `π : 𝒮_{/twoPoints} ⟶ 𝒮` over the 2-point space `twoPoints` gives
   an edge of `lTopEt.{u}` that is **not** an equivalence (showing `lTopEt.{u}` strictly contains
   the equivalence core of `LTop.{u}`), while `rTopEtToLTopEtOp.{u}` and `lTopEtToRTopEtOp.{u}`
   strictly preserve the vertices `𝒮` and `𝒮_{/twoPoints}` and exchange `π.lTopEtEdge` with
   `π.rTopEtEdge` up to homotopy inside `LTop^ét` and `RTop^ét`.
2. **Positive moving witness (non-equivalence slice pullback `𝒮_{/point} ⟶ 𝒮_{/twoPoints}`)**:
   pulling back along the point inclusion `inclusion false : point ⟶ twoPoints` produces an étale
   geometric morphism between distinct slice ∞-topoi whose `LTop`-edge belongs to `lTopEt.{u}` and
   is exchanged with its `rTopEt`-edge by `rTopEtToLTopEtOp.{u}`.
3. **Negative witness (non-étale morphism `𝒮^{Δ¹} ⟶ 𝒮^{Δ⁰}` in `LTop` outside `LTop^ét`)**:
   the geometric morphism `π : 𝒮^{Δ¹} ⟶ 𝒮^{Δ⁰}` from `Examples.AlgebraicGeometricMorphisms` is
   not algebraic, hence not étale: its `LTop`-edge does not lie in `lTopEt.{u}`, its image under
   `lTopToRTopOp.{u}` does not lie in `(rTopEt.{u})ᵒᵖ`, and consequently `lTopEt.{u} < ⊤` is a
   strict subcategory of `LTop.{u}`.
4. **Canonical equivalence & homotopy-category isomorphism at symbolic universe `u`**:
   exercises `canonicalEquivalence_rTopEt_lTopEtOp.{u}` and `rTopEtIsoLTopEtOpInLocalization`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.EtaleSliceFibration
  HigherToposTheory.ProperGeometricMorphisms Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LTopEtaleDuality

noncomputable section

private theorem categoricalEquivalences_of_eqToHom {X X' Y Y' : SSet.{u + 1}} (hX : X' = X)
    (hY : Y = Y') {f : X ⟶ Y} (h : categoricalEquivalences (eqToHom hX ≫ f ≫ eqToHom hY)) :
    categoricalEquivalences f := by
  subst hX hY
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h

/-! ### 1. Positive moving witness: `𝒮_{/twoPoints} ⟶ 𝒮` in `LTop^ét` and `RTop^ét ≃ (LTop^ét)ᵒᵖ` -/

/-- The slice geometric morphism `π : 𝒮_{/twoPoints} ⟶ 𝒮` yields an edge of `lTopEt.{u}` which is
not an equivalence in `lTopEt.{u}`, and is exchanged with `π.rTopEtEdge` by the canonical
equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ`. -/
theorem witness_etale_slice_nonEquivalence_and_duality :
    let S := AlgebraicGeometricMorphisms.twoPoints.{u}
    ∃ (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u})
      (hE : π.IsEtale),
      SSet.yonedaEquiv π.lTopEdge ∈ lTopEt.{u}.obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv π.rTopEdge ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (π.lTopEtEdge hE)))) ∧
      AreHomotopic (π.rTopEtEdge hE ≫ rTopEtToLTopEtOp.{u}) (opEdgeMap (π.lTopEtEdge hE)) ∧
      AreHomotopic (π.lTopEtEdge hE ≫ lTopEtToRTopEtOp.{u}) (opEdgeMap (π.rTopEtEdge hE)) ∧
      AreHomotopic (opEdgeMap (π.rTopEtEdge hE) ≫ rTopEtOpToLTopEt.{u}) (π.lTopEtEdge hE) ∧
      rTopEtToLTopEtOp.{u}.app (op ⦋0⦌) ⟨rTopVertexOf π.sourceTopos, mem_rTopEt_vertex _⟩ =
        (opObjEquiv (X := (lTopEt.{u} : SSet.{u + 2}))).symm
          ⟨lTopVertexOf π.sourceTopos, mem_lTopEt_vertex _⟩ := by
  let S := AlgebraicGeometricMorphisms.twoPoints.{u}
  obtain ⟨π, hπ, hE⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice S
  refine ⟨π, hE, π.lTopEdge_mem_lTopEt_iff.2 hE, π.rTopEdge_mem_rTopEt_iff.2 hE, ?_,
    rTopEtToLTopEtOp_geometricMorphism_edge π hE,
    lTopEtToRTopEtOp_geometricMorphism_edge π hE,
    rTopEtOpToLTopEt_geometricMorphism_edge π hE,
    rTopEtToLTopEtOp_vertex ⟨rTopVertexOf π.sourceTopos, mem_rTopEt_vertex _⟩⟩
  intro hIso
  have hCatEdge : categoricalEquivalences
      (edgeInverseImage ((Edge.mk' (SSet.yonedaEquiv (π.lTopEtEdge hE))).map lTopEt.{u}.ι)) :=
    (isIso_homMk_lTopEt_iff_categoricalEquivalences _).1 hIso
  have hInv : categoricalEquivalences π.inverseImage := by
    let C : SmallQuasicategory.{u + 1} := ⟨spaces.{u}, π.targetTopos.quasicategory⟩
    let D : SmallQuasicategory.{u + 1} :=
      ⟨simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
        π.sourceTopos.quasicategory⟩
    have hsim : (SSet.yonedaEquiv (π.lTopEtEdge hE)).1.1 =
        SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage) := by
      have h1 : (SSet.yonedaEquiv (π.lTopEtEdge hE)).1 = SSet.yonedaEquiv π.lTopEdge := by
        rw [← π.lTopEtEdge_comp_ι hE, SSet.yonedaEquiv_comp]; rfl
      have h2 : (SSet.yonedaEquiv π.lTopEdge).1 = SSet.yonedaEquiv (π.lTopEdge ≫ LTop.{u}.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [h1, h2, π.lTopEdge_comp_ι]
    have hCatOne : categoricalEquivalences
        (catInfinityOneSimplexFunctor
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage))) := by
      rw [← hsim]
      exact hCatEdge
    have hsrc : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 1
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage))) = C := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm π.inverseImage).property.1
    have htgt : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage))) = D := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm π.inverseImage).property.2
    have hEqF : catInfinityOneSimplexFunctor
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.inverseImage)) =
        eqToHom (congrArg Subtype.val hsrc) ≫ π.inverseImage ≫
          eqToHom (congrArg Subtype.val htgt).symm := by
      have key (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
          (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
          (hg : g.val = ((catInfinity.edgeEquiv C D).symm π.inverseImage).val) :
          catInfinity.edgeEquiv A B g =
            eqToHom (congrArg Subtype.val hA) ≫ π.inverseImage ≫
              eqToHom (congrArg Subtype.val hB).symm := by
        subst hA hB
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hge : g = (catInfinity.edgeEquiv _ _).symm π.inverseImage := Subtype.ext hg
        rw [hge, Equiv.apply_symm_apply]
      exact key _ _ hsrc htgt _ (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    rw [hEqF] at hCatOne
    exact categoricalEquivalences_of_eqToHom _ _ hCatOne
  -- If `π.inverseImage` were a categorical equivalence, it would be essentially surjective on `h(𝒮_{/S})`,
  -- contradicting the empty hom-set between the two distinct point inclusions `false, true : * ⟶ S`.
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hInv).isEquivalence_mapHomotopyCategory
  have : (mapHomotopyCategory π.inverseImage).EssSurj := inferInstance
  obtain ⟨adj⟩ := hπ.nonempty_adjunction
  obtain ⟨K, ⟨i⟩⟩ := this.mem_essImage (HomotopyCategory.mk (inclusionVertex.{u} true))
  have hs (b : Bool) : (mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S))).obj (HomotopyCategory.mk (inclusionVertex b)) = HomotopyCategory.mk point :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex _)
  exact (isEmpty_hom_inclusionVertex (a := false) (b := true) (by decide)).false
    (adj.homEquiv _ _ (eqToHom ((hs false).trans (hs true).symm) ≫
      (adj.homEquiv _ _).symm i.inv) ≫ i.hom)

/-! ### 2. Positive moving witness: slice pullback along `inclusion false : point ⟶ twoPoints` -/

/-- Pullback along the non-equivalence `inclusion false : point ⟶ twoPoints` yields an étale
geometric morphism `𝒮_{/point} ⟶ 𝒮_{/twoPoints}` whose `LTop`-edge belongs to `lTopEt.{u}` and
is exchanged with its `RTop^ét`-edge by `rTopEtToLTopEtOp.{u}`. -/
theorem witness_etale_slicePullback_duality :
    let α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
      SSet.yonedaEquiv.symm (inclusion.{u} false).edge
    ∃ (ψ : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint α 0))
        (simplicialOvercategory (edgeEndpointPoint α 1)))
      (hE : ψ.IsEtale),
      SSet.yonedaEquiv ψ.lTopEdge ∈ lTopEt.{u}.obj (op ⦋1⦌) ∧
      AreHomotopic (ψ.rTopEtEdge hE ≫ rTopEtToLTopEtOp.{u}) (opEdgeMap (ψ.lTopEtEdge hE)) := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  let α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    SSet.yonedaEquiv.symm (inclusion.{u} false).edge
  obtain ⟨φ, -, hE⟩ :=
    exists_etaleLeftGeometricMorphism_slicePullback isInfinityTopos_spaces.{u} α
  let ψ := φ.toGeometricMorphism
  exact ⟨ψ, hE, ψ.lTopEdge_mem_lTopEt_iff.2 hE, rTopEtToLTopEtOp_geometricMorphism_edge ψ hE⟩

/-! ### 3. Negative witness: non-étale geometric morphism in `LTop` outside `LTop^ét` -/

/-- A genuine geometric morphism of ∞-topoi whose `LTop`-edge does not lie in `LTop^ét`, and whose
image under `lTopToRTopOp` does not lie in `(RTop^ét)ᵒᵖ`. -/
theorem exists_notMem_lTopEt :
    ∃ e : (LTop.{u} : SSet.{u + 2}) _⦋1⦌,
      e ∉ lTopEt.{u}.obj (op ⦋1⦌) ∧
      opObjEquiv (lTopToRTopOp.{u}.app (op ⦋1⦌) e) ∉ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨π, -, hπ⟩ := exists_not_isAlgebraic.{u}
  have hNotL : SSet.yonedaEquiv π.lTopEdge ∉ lTopEt.{u}.obj (op ⦋1⦌) := fun h ↦
    hπ (π.lTopEdge_mem_lTopEt_iff.1 h).isAlgebraic
  exact ⟨SSet.yonedaEquiv π.lTopEdge, hNotL, fun hR ↦
    hNotL ((lTopToRTopOp_mem_rTopEt_iff _).1 hR)⟩

/-- `LTop^ét` is a strict subcategory of `LTop`. -/
theorem lTopEt_lt_top : lTopEt.{u} < ⊤ := by
  refine lt_top_iff_ne_top.2 fun h ↦ ?_
  obtain ⟨e, he, -⟩ := exists_notMem_lTopEt.{u}
  exact he (h ▸ trivial)

/-! ### 4. Canonical equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ` and localization isomorphism -/

/-- The canonical equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ` and canonical isomorphism in the localization
of `SSet.{u + 2}` at categorical equivalences hold at arbitrary symbolic universe `u`. -/
theorem witness_canonicalEquivalence_and_localization :
    SimplicialMap.IsCategoricalEquivalence rTopEtToLTopEtOp.{u} ∧
    SimplicialMap.IsCategoricalEquivalence lTopEtOpToRTopEt.{u} ∧
    AreHomotopic (rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2})) ∧
    AreHomotopic (lTopEtOpToRTopEt.{u} ≫ rTopEtToLTopEtOp.{u})
      (𝟙 (lTopEt.{u} : SSet.{u + 2}).op) ∧
    Nonempty (SSet.categoricalEquivalences.{u + 2}.Q.obj (rTopEt.{u} : SSet.{u + 2}) ≅
      SSet.categoricalEquivalences.{u + 2}.Q.obj (lTopEt.{u} : SSet.{u + 2}).op) :=
  let h := canonicalEquivalence_rTopEt_lTopEtOp.{u}
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    ⟨rTopEtIsoLTopEtOpInLocalization SSet.categoricalEquivalences.{u + 2}.Q⟩⟩

end

end HigherToposTheory.Examples.LTopEtaleDuality
