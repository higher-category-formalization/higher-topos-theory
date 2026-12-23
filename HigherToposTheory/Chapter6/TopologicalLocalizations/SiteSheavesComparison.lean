module

public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Comparison of the two presentations of sheaves on a site

[HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597) (April 2017,
printed p. 579) defines `Shv(C)` as the presheaves which are local for the monomorphisms
`U ⟶ j(c)` corresponding to covering sieves. `SiteSheaves.sheavesOnSite` uses every such
monomorphism, while `siteSheaves` uses the canonical monomorphism `monoOfSieve R` of each covering
sieve `R`. This file proves that the two full subcategories coincide.

- `mem_sieveOfArrow_iff`: a map `f : d ⟶ c` lies in the sieve of `w : U ⟶ j(c)` exactly when `j(f)`
  factors through `w` by a 2-simplex.
- `correspondsToSieve_iff_sieveOfArrow_eq`: `w` corresponds to `R` in the sense of
  `SiteSheaves.CorrespondsToSieve` exactly when `sieveOfArrow w = R`.
- `correspondsToSieve_monoOfSieve`: the canonical monomorphism of `R` corresponds to `R`.
- `isSiteSheaf_iff_isLocal_coveringSubobjectMaps` and `siteSheaves_eq_sheavesOnSite`.
- `mem_invertedArrows_iff_mem_sieves`: HTT Lemma 6.2.2.16 as printed. For a left adjoint `L` of
  `siteSheaves J ⊆ P(C)` and a monomorphism `i : U ⟶ j(c)` corresponding to a sieve `R`, `L i` is
  an equivalence if and only if `R` covers.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem homMk_comp_eqToHom {X : SSet.{u}} {a b b' : X _⦋0⦌} (e : X.Edge a b)
    (h : b = b') :
    homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h) = homMk (e.ofEq rfl h) := by
  subst h
  rfl

private theorem δ_yonedaEquiv' {X : SSet.{u}} {n : ℕ} (σ : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (i : Fin (n + 2)) : X.δ i (yonedaEquiv σ) = yonedaEquiv (stdSimplex.δ i ≫ σ) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem face_vertices {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 = edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 ∧
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 = edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
  constructor <;>
  · refine congrArg (σ.app (op ⦋0⦌)) ?_
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl

/-- In a quasicategory, `h` factors through `w` in the homotopy category exactly when some
2-simplex has faces `w` and `h`. -/
private theorem exists_comp_eq_iff {Q : SSet.{u}} [Q.Quasicategory] {x y z : Q _⦋0⦌}
    (w : Q.Edge y z) (h : Q.Edge x z) :
    (∃ g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, g ≫ homMk w = homMk h) ↔
      ∃ σ : (Δ[2] : SSet.{u}) ⟶ Q, stdSimplex.δ (0 : Fin 3) ≫ σ = yonedaEquiv.symm w.edge ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = yonedaEquiv.symm h.edge := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg
    refine ⟨yonedaEquiv.symm t.simplex, ?_, ?_⟩
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg _ t.d₀
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg _ t.d₁
  · rintro ⟨σ, h₀, h₁⟩
    have hv := face_vertices σ
    have hx : edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 = x := by
      rw [h₁, ← edge_δ_one, Equiv.apply_symm_apply, h.src_eq]
    have hy : edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 = y := by
      rw [h₀, ← edge_δ_one, Equiv.apply_symm_apply, w.src_eq]
    let e : Q.Edge x y := (edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ σ)).ofEq
      (hv.1.trans hx) (hv.2.trans hy)
    refine ⟨homMk e, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (yonedaEquiv σ) ?_ ?_ ?_)⟩
    · exact δ_yonedaEquiv' σ 2
    · rw [δ_yonedaEquiv', h₀, Equiv.apply_symm_apply]
    · rw [δ_yonedaEquiv', h₁, Equiv.apply_symm_apply]

variable {C : SSet.{u}} [C.Quasicategory]

/-- A map `f : d ⟶ c` of `C` lies in the sieve of `w : U ⟶ j(c)` exactly when `j(f)` factors through
`w` by a 2-simplex of `P(C)`. -/
theorem mem_sieveOfArrow_iff {c : C _⦋0⦌} (w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C)
    (hw : edgeTarget w = printedYonedaVertex c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (sieveOfArrow w hw).obj (HomotopyCategory.mk v) ↔
      ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C, stdSimplex.δ (0 : Fin 3) ≫ σ = w ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = SiteSheaves.yonedaArrow (overVertexEdge c v) := by
  rw [sieveOfArrow, sieveEquivObjectSieve_apply_obj]
  let H : (presheaves C).Edge
      (printedYonedaVertex ((simplicialOvercategoryProjection
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v)) (printedYonedaVertex c) :=
    Edge.mk (yonedaEquiv (SiteSheaves.yonedaArrow (overVertexEdge c v)))
      (by rw [edge_δ_one, SiteSheaves.yonedaArrow_vertex, overVertexEdge_source])
      (by rw [edge_δ_zero, SiteSheaves.yonedaArrow_vertex, overVertexEdge_target])
  have hH : (printedYonedaHomotopyFunctor C).map (homMk (overVertexEdgeStruct c v)) = homMk H := rfl
  change (∃ g, g ≫ homMk (edgeOfMap w) ≫ eqToHom _ = _) ↔ _
  rw [overHomotopyFunctor_obj_mk]
  have hc : homMk (edgeOfMap w) ≫ eqToHom (congrArg HomotopyCategory.mk hw) =
      homMk ((edgeOfMap w).ofEq rfl hw) := homMk_comp_eqToHom _ hw
  refine (exists_congr fun g ↦ ?_).trans
    ((exists_comp_eq_iff ((edgeOfMap w).ofEq rfl hw) H).trans ?_)
  · change g ≫ homMk (edgeOfMap w) ≫ eqToHom (congrArg HomotopyCategory.mk hw) = _ ↔ _
    rw [hc]
    exact Iff.of_eq (congrArg (g ≫ homMk ((edgeOfMap w).ofEq rfl hw) = ·) hH)
  have e₁ : yonedaEquiv.symm ((edgeOfMap w).ofEq rfl hw).edge = w := Equiv.symm_apply_apply _ _
  have e₂ : yonedaEquiv.symm H.edge = SiteSheaves.yonedaArrow (overVertexEdge c v) :=
    Equiv.symm_apply_apply _ _
  rw [e₁, e₂]

/-- `w` corresponds to the sieve `R` in the sense of `SiteSheaves.CorrespondsToSieve` exactly when
`sieveOfArrow w = R`. -/
theorem correspondsToSieve_iff_sieveOfArrow_eq {c : C _⦋0⦌} {R : ObjectSieve c}
    (w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (hw : edgeTarget w = printedYonedaVertex c) :
    SiteSheaves.CorrespondsToSieve R w ↔ sieveOfArrow w hw = R := by
  constructor
  · rintro ⟨-, h⟩
    ext x
    induction x using HomotopyCategory.rec with
    | mk v => rw [mem_sieveOfArrow_iff, h v]
  · rintro rfl
    exact ⟨hw, fun v ↦ mem_sieveOfArrow_iff w hw v⟩

/-- The canonical monomorphism `monoOfSieve R` corresponds to `R`. -/
theorem correspondsToSieve_monoOfSieve {c : C _⦋0⦌} (R : ObjectSieve c) :
    SiteSheaves.CorrespondsToSieve R (monoOfSieve R) :=
  (correspondsToSieve_iff_sieveOfArrow_eq _ (monoOfSieve_target R)).2 (sieveOfArrow_monoOfSieve R)

private theorem isMonomorphism_iff_of_edge_eq {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (e : X.Edge a b) (e' : X.Edge a' b') (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- A presheaf is local for the canonical covering monomorphisms exactly when it is local for every
monomorphism corresponding to a covering sieve. -/
theorem isSiteSheaf_iff_isLocal_coveringSubobjectMaps (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) :
    IsSiteSheaf J F ↔
      LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps J) F := by
  unfold IsSiteSheaf LocalEquivalences.IsLocal
  constructor
  · rintro hF w ⟨hm, c, R, hR, hcorr⟩
    have hw : edgeTarget w = printedYonedaVertex c := hcorr.1
    have hs : homotopySieveOfArrow (monoOfSieve R) (monoOfSieve_target R) =
        homotopySieveOfArrow w hw :=
      (sieveEquivObjectSieve c).injective
        ((sieveOfArrow_monoOfSieve R).trans ((correspondsToSieve_iff_sieveOfArrow_eq w hw).1 hcorr).symm)
    have hmem : monoOfSieve R ∈ stronglySaturatedClosure.{u + 1, u} (coveringMonos J) :=
      subset_stronglySaturatedClosure _ ⟨c, R, hR, rfl⟩
    have hw' := (mem_iff_of_homotopySieve_eq (isStronglySaturated_stronglySaturatedClosure _)
      (monoOfSieve_target R) hw (isMonomorphism_monoOfSieve R)
      ((isMonomorphism_iff_of_edge_eq (edgeOfMap w)
        (Edge.mk' (SSet.yonedaEquiv w)) rfl).1 hm) hs).1 hmem
    exact (isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure J w).2 hw' F hF
  · rintro hF m ⟨c, R, hR, rfl⟩
    exact hF _ ⟨(isMonomorphism_iff_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R)))
      (edgeOfMap (monoOfSieve R)) rfl).1
      (isMonomorphism_monoOfSieve R), c, R, hR,
      correspondsToSieve_monoOfSieve R⟩

/-- **HTT Definition 6.2.2.6.** The full subcategory `siteSheaves J` of presheaves local for the
canonical covering monomorphisms is `SiteSheaves.sheavesOnSite J`. -/
theorem siteSheaves_eq_sheavesOnSite (J : InfinityGrothendieckTopology C) :
    siteSheaves J = SiteSheaves.sheavesOnSite J :=
  congrArg (fullSubcategory (presheaves C))
    (funext fun _ ↦ propext (isSiteSheaf_iff_isLocal_coveringSubobjectMaps J _))


/-- **HTT Lemma 6.2.2.16.** Let `L` be a left adjoint of the inclusion `siteSheaves J ⊆ P(C)`, and
let `w : U ⟶ j(c)` be a monomorphism corresponding to a sieve `R` on `c`. Then `L w` is an
equivalence if and only if `R` is a covering sieve. -/
theorem mem_invertedArrows_iff_mem_sieves (J : InfinityGrothendieckTopology C)
    {L : presheaves C ⟶ (siteSheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (siteSheaves J).ι)
    {c : C _⦋0⦌} {R : ObjectSieve c} {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hm : IsMonomorphism (edgeOfMap w)) (hcorr : SiteSheaves.CorrespondsToSieve R w) :
    w ∈ invertedArrows L ↔ R ∈ J.sieves c := by
  have hw : edgeTarget w = printedYonedaVertex c := hcorr.1
  have hs : homotopySieveOfArrow (monoOfSieve R) (monoOfSieve_target R) =
      homotopySieveOfArrow w hw :=
    (sieveEquivObjectSieve c).injective
      ((sieveOfArrow_monoOfSieve R).trans ((correspondsToSieve_iff_sieveOfArrow_eq w hw).1 hcorr).symm)
  rw [invertedArrows_sheafification_eq_stronglySaturatedClosure J hL,
    ← mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff J R,
    isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure]
  exact (mem_iff_of_homotopySieve_eq (isStronglySaturated_stronglySaturatedClosure _)
    (monoOfSieve_target R) hw (isMonomorphism_monoOfSieve R)
    ((isMonomorphism_iff_of_edge_eq (edgeOfMap w) (Edge.mk' (SSet.yonedaEquiv w)) rfl).1 hm)
    hs).symm

end

end HigherToposTheory
