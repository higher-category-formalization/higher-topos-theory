module

public import HigherToposTheory.Chapter6.GeneratedSieveImage
public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.CotopologicalEffectiveEpimorphisms
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.InitialSheaves
import all HigherToposTheory.Chapter6.GeneratedSieveImage
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism

/-!
# Sheaf-valued right adjoints and effective epimorphisms

[HTT Lemma 6.2.3.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=611) (April 2017,
printed pp. 593–594).
Let `X` be an ∞-topos, `C` a small ∞-category with a Grothendieck topology, and
`f_* : X ⟶ 𝒫(C)` a functor with a left exact left adjoint `f^*`. If `f^*` carries the map
`∐ j(C_α) ⟶ j(C)` to an effective epimorphism for every family generating a covering sieve,
then `f_*` takes values in sheaves, and conversely
(`mem_sheavesOnSite_iff_isEffectiveEpimorphism`).

## Models

`IsInfinityTopos.{u, u + 1}` and HTT Lemma 6.2.3.18 (`Chapter6/GeneratedSieveImage.lean`) use
`PresheafAmbient.presheaves.{u, u + 1} C`. The sheaves `SiteSheaves.sheavesOnSite J` of
`Chapter6/InitialSheaves.lean` are a subcomplex of `presheaves C`. At the ambient level `u + 1`
the two are isomorphic (`presheavesIso`). A map `w` corresponding to a sieve `R` in the sense of
`SiteSheaves.CorrespondsToSieve` gives the ambient edge `ambientEdge`. Each arrow of `R` has a
triangle through it in the presheaf slice of 6.2.3.18
(`nonempty_edge_ambientEdge`).

## Proof of (2) ⇒ (1)

Let `w : U ⟶ j(C)` be a monomorphism corresponding to a covering sieve `R`, and take for the
family all the arrows of `R`. The induced map `u : ∐ j(C_α) ⟶ j(C)` factors as `w ∘ s` in the
homotopy category, through the generator triangles and the coproduct (`CoproductCone.desc`).
By (2) `f^* u` is an effective epimorphism. Since `f^*` is left exact, `f^* w` is a monomorphism
(`IsLeftExact.isTruncatedMorphism_map`). An effective epimorphism which factors through a
monomorphism makes it an equivalence (`IsEffectiveEpimorphism.isIso_of_isTruncatedMorphism`). By
adjunction `f_* x` is then local for `w`.

HTT uses Corollary 6.2.3.12 for the cancellation step; the extremality of effective epimorphisms
replaces it here.

## Proof of (1) ⇒ (2)

HTT factors `f^*` through the sheafification. Instead, factor the coproduct map `u` as an
effective epimorphism `g` followed by a monomorphism `p`
(`IsInfinityTopos.exists_connective_truncated_factorization`). Lifting against the monomorphism of
the generated sieve shows that `p` corresponds to the generated sieve (HTT Lemma 6.2.3.18), so it
is a covering monomorphism (`exists_triangle_of_hom`, `nonempty_edge_of_triangle`). Since every
`f_* x` is a sheaf, `f^* p` is an equivalence by adjunction, and `f^* g` is an effective
epimorphism by HTT Remark 6.2.3.6.

## The form of condition (2)

`mem_sheavesOnSite_iff_isEffectiveEpimorphism` states (2) for `f^*` applied to the coproduct map in
`𝒫(C)`. `mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone` states it in the printed form: for
any coproduct `∐ f^* j(C_α)` formed in `X` (`ImageCoproductCone`), the map to `f^* j(C)` induced by
the `f^* j(v_α)` is an effective epimorphism. The left adjoint `f^*` carries the coproduct of
`𝒫(C)` to such a coproduct (`imageCone`), and any two such coproducts are equivalent over
`f^* j(C)` (`ImageCoproductCone.isEffectiveEpimorphism_iff`).
-/

public section

open CategoryTheory Limits Opposite SSet MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u a v

namespace HigherToposTheory.SheafPushforwardCriterion

open RepresentableSubobjects GeneratedSieveImage SiteSheaves

noncomputable section

/-! ### Triangles in the homotopy category -/

/-- An edge between vertices of a point slice gives a triangle in the homotopy category. -/
theorem exists_comp_homMk_of_edge {D : SSet.{u}} {a b x : D _⦋0⦌} {f : Edge a x}
    {g : Edge b x} (E : Edge (overcategoryVertex f) (overcategoryVertex g)) :
    ∃ s : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, s ≫ homMk g = homMk f :=
  ⟨sourceHom (homMk E), sourceHom_comp_homMk _⟩

/-- A `2`-simplex with prescribed faces `δ 1` and `δ 0` gives a triangle in the homotopy
category. -/
theorem exists_homMk_comp_of_simplex {Y : SSet.{u}} {a b x : Y _⦋0⦌}
    (σ : (Δ[2] : SSet.{u}) ⟶ Y) (f : Edge a x) (g : Edge b x)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge) :
    ∃ h : Edge a b, homMk h ≫ homMk g = homMk f := by
  have e := edgeVertex_face σ
  rw [h₀, h₁] at e
  have ha : edgeVertex (SSet.yonedaEquiv.symm f.edge) 0 = a := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, f.src_eq]
  have hb : edgeVertex (SSet.yonedaEquiv.symm g.edge) 0 = b := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, g.src_eq]
  refine ⟨(edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ σ)).ofEq (e.1.trans ha) (e.2.trans hb),
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

/-- Transport of a property of edges along equalities of endpoints. -/
theorem edge_ofEq_iff {Y : SSet.{u}} (P : ∀ a b : Y _⦋0⦌, Edge a b → Prop)
    {x y x' y' : Y _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y') :
    P x' y' (e.ofEq hx hy) ↔ P x y e := by
  subst hx hy; rfl

/-! ### Comparison of the presheaf models -/

/-- The arrow read from a slice vertex is the join presentation of the same vertex. -/
theorem sliceArrow_edge_eq_overVertexEdge {C : SSet.{u}} {c : C _⦋0⦌}
    (v : (pointSlice c) _⦋0⦌) : (sliceArrow v).edge = SSet.yonedaEquiv (overVertexEdge c v) := by
  rw [sliceArrow_edge, overVertexEdge, simplicialOvercategoryVertexEquiv, Equiv.trans_apply,
    SSet.yonedaEquiv_symm_zero]

/-- The two presheaf models agree at the ambient level `u + 1`. -/
abbrev presheavesIso (C : SSet.{u}) : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
  uliftFunctorSelfIso.{u + 1} _

/-- A map of `presheaves C` corresponding to a sieve on `c`, as an ambient edge into the
representable of HTT Lemma 6.2.3.18. -/
def ambientEdge {C : SSet.{u}} {c : C _⦋0⦌} {R : ObjectSieve c}
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hc : CorrespondsToSieve R w) :
    Edge ((presheavesIso C).inv.app (op ⦋0⦌) (edgeVertex w 0)) (representable.{u, u + 1} c) :=
  ((edgeOfMap w).map (presheavesIso C).inv).ofEq rfl (by rw [hc.1]; rfl)

/-- A triangle of `presheaves C` through a map whose ambient image is `i` gives a map of the
presheaf slice from the Yoneda arrow. -/
theorem nonempty_edge_of_triangle {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {U : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌} (i : Edge U (representable.{u, u + 1} c))
    {v : (pointSlice c) _⦋0⦌} (σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ ≫ (presheavesIso C).inv = SSet.yonedaEquiv.symm i.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = yonedaArrow (overVertexEdge c v)) :
    Nonempty (Edge (yonedaSliceVertex.{u, u + 1} c v) (overcategoryVertex i)) := by
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (presheaves.quasicategory C)
  obtain ⟨h, hh⟩ := exists_homMk_comp_of_simplex (σ ≫ (presheavesIso C).inv)
    (sliceArrow (yonedaSliceVertex.{u, u + 1} c v)) i (by
      rw [← Category.assoc, h₁]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yonedaSliceVertex_arrow,
        yonedaEquiv_yonedaArrow, sliceArrow_edge_eq_overVertexEdge]
      rfl) h₀
  obtain ⟨E, -⟩ := exists_edge_overcategoryVertex hh
  exact ⟨E.ofEq (overcategoryVertex_sliceArrow _) rfl⟩

/-- A map of the presheaf slice from a Yoneda arrow gives a triangle of `presheaves C`. -/
theorem exists_triangle_of_hom {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {U : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌} (p : Edge U (representable.{u, u + 1} c))
    {v : (pointSlice c) _⦋0⦌}
    (k : HomotopyCategory.mk (yonedaSliceVertex.{u, u + 1} c v) ⟶
      HomotopyCategory.mk (overcategoryVertex p)) :
    ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C,
      stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm p.edge ≫ (presheavesIso C).hom ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = yonedaArrow (overVertexEdge c v) := by
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (presheaves.quasicategory C)
  let : (presheafSlice.{u, u + 1} c).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨E, -⟩ := exists_edge_of_homotopyCategory_hom k
  obtain ⟨s, hs⟩ := exists_comp_homMk_of_edge (g := p)
    (f := sliceArrow (yonedaSliceVertex.{u, u + 1} c v))
    (E.ofEq (overcategoryVertex_sliceArrow _).symm rfl)
  obtain ⟨h, rfl⟩ := exists_edge_of_homotopyCategory_hom s
  obtain ⟨T⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hs
  refine ⟨SSet.yonedaEquiv.symm T.simplex ≫ (presheavesIso C).hom, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    erw [T.d₀]
    rfl
  · rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    erw [T.d₁]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    erw [yonedaSliceVertex_arrow.{u, u + 1}]
    rw [yonedaEquiv_yonedaArrow, sliceArrow_edge_eq_overVertexEdge]
    rfl

/-- **Comparison of the sieve correspondences.** Each arrow of the sieve has a triangle through
the ambient edge in the presheaf slice of HTT Lemma 6.2.3.18. -/
theorem nonempty_edge_ambientEdge {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {R : ObjectSieve c} {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hc : CorrespondsToSieve R w) {v : (pointSlice c) _⦋0⦌} (hv : R.obj (HomotopyCategory.mk v)) :
    Nonempty (Edge (yonedaSliceVertex.{u, u + 1} c v) (overcategoryVertex (ambientEdge hc))) := by
  obtain ⟨σ, h₀, h₁⟩ := (hc.2 v).1 hv
  refine nonempty_edge_of_triangle _ σ ?_ h₁
  rw [← Category.assoc, h₀]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

/-! ### The criterion -/

/-- The step (2) ⇒ (1) of HTT Lemma 6.2.3.19 at one monomorphism `i` into a representable. If
each generator has a triangle through `i`, a functor `F` carries `i` to a monomorphism, and `F`
carries the coproduct map to an effective epimorphism, then `F i` is an equivalence. -/
theorem isIso_map_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {A : Type a} [Small.{u} A] {f : A → (pointSlice c) _⦋0⦌} (q : CoproductCone.{u, u + 1} f)
    {U : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌}
    (i : Edge U (representable.{u, u + 1} c))
    (g : ∀ α, Edge (yonedaSliceVertex.{u, u + 1} c (f α)) (overcategoryVertex i))
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : ∀ p : (simplexCategoryNerve.{u + 1}).op ⟶ X, ∃ c, IsInfinityColimit p c)
    (F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X)
    (hi : IsTruncatedMorphism (-1) (i.map F))
    (he : IsEffectiveEpimorphism (q.arrow.map F)) : IsIso (homMk (i.map F)) := by
  obtain ⟨s, hs⟩ := exists_comp_homMk_of_edge
    ((q.desc g).ofEq (overcategoryVertex_sliceArrow q.apex).symm rfl)
  exact he.isIso_of_isTruncatedMorphism hX hi ((mapHomotopyCategory F).map s)
    (((mapHomotopyCategory F).map_comp s (homMk i)).symm.trans
      (congrArg (mapHomotopyCategory F).map hs))

/-- **HTT Lemma 6.2.3.19, (2) ⇒ (1).** Let `X` be an ∞-topos and `f_* : X ⟶ 𝒫(C)` a functor
with a left exact left adjoint `f^*`. Suppose that for every family of arrows `C_α ⟶ C` which
generates a covering sieve, `f^*` carries the induced map `∐ j(C_α) ⟶ j(C)` to an effective
epimorphism of `X`. Then `f_*` factors through the sheaves `Shv(C) ⊆ 𝒫(C)`. -/
theorem mem_sheavesOnSite_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {fStar : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    {fInv : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint fInv fStar) (hLex : IsLeftExact fInv)
    (h2 : ∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
      ∀ q : CoproductCone.{u, u + 1} f, IsEffectiveEpimorphism (q.arrow.map fInv))
    (x : X _⦋0⦌) : ULift.down (fStar.app (op ⦋0⦌) x) ∈ (sheavesOnSite J).obj (op ⦋0⦌) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  let e := presheavesIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have he : IsLeftExact e.inv := by
    let : (presheaves C).op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  have hD : ConnectivityAmbient (presheaves C) :=
    (IsInfinityTopos.of_iso e.symm (isInfinityTopos_presheaves'.{u, u + 1} C)).connectivityAmbient
  have hlim : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ presheaves C, ∃ c, IsInfinityLimit p c :=
    fun K _ p ↦ by
      obtain ⟨q, hq, hl⟩ := hD.exists_isLimitDiagram K p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let F' := e.inv ≫ fInv
  have hAdj' : IsQuasicategoryLeftAdjoint F' (fStar ≫ e.hom) :=
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp [F']) (by simp)
  refine (mem_sheavesOnSite_iff J _).2 ?_
  rintro w ⟨hw, c, R, hR, hc⟩
  -- The family of all arrows of the covering sieve generates it.
  let A := {v : (pointSlice c) _⦋0⦌ // R.obj (HomotopyCategory.mk v)}
  let f : A → (pointSlice c) _⦋0⦌ := Subtype.val
  have hgen : generated f = R := by
    refine le_antisymm ((generated_le_iff f R).2 fun α ↦ α.2) fun k hk ↦ ?_
    obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective k
    rw [homotopyCategory_objEquiv_symm] at hk ⊢
    exact generator_mem f ⟨v, hk⟩
  have hy : F'.app (op ⦋0⦌) (edgeVertex w 1) =
      fInv.app (op ⦋0⦌) (representable.{u, u + 1} c) := by
    rw [hc.1]; rfl
  have key : (ambientEdge hc).map fInv = ((edgeOfMap w).map F').ofEq rfl hy := Edge.ext rfl
  -- `f^* w` is a monomorphism.
  have hm : IsTruncatedMorphism (-1) ((ambientEdge hc).map fInv) := by
    rw [key, edge_ofEq_iff (fun _ _ k ↦ IsTruncatedMorphism (-1) k)]
    exact IsLeftExact.isTruncatedMorphism_map (F := F') (he.comp hLex) hlim (-1) (edgeOfMap w) hw
  -- `f^* w` is an equivalence.
  have hIso := isIso_map_of_isEffectiveEpimorphism (coproductCone.{u, u + 1} f) (ambientEdge hc)
    (fun α ↦ (nonempty_edge_ambientEdge hc α.2).some)
    hX.connectivityAmbient.exists_isInfinityColimit fInv hm (h2 c A f (hgen ▸ hR) _)
  rw [key, edge_ofEq_iff (fun _ _ k ↦ IsIso (homMk k))] at hIso
  -- By adjunction, `f_* x` is local for `w`.
  have hloc := (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj'
    (edgeOfMap w)).1 hIso x
  have := (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose (edgeOfMap w) _).2 hloc
  rwa [show SSet.yonedaEquiv.symm (edgeOfMap w).edge = w from Equiv.symm_apply_apply _ _] at this

/-- **HTT Lemma 6.2.3.19, (1) ⇒ (2).** If `f_*` takes values in sheaves, then for every small
family of arrows `C_α ⟶ C` which generates a covering sieve, `f^*` carries the induced map
`∐ j(C_α) ⟶ j(C)` to an effective epimorphism. The coproduct map factors as an effective
epimorphism followed by the monomorphism of the generated sieve (HTT Lemma 6.2.3.18). The left
adjoint `f^*` preserves effective epimorphisms (HTT Remark 6.2.3.6), and it inverts the covering
monomorphism because every `f_* x` is local for it. No sheafification functor is used. -/
theorem isEffectiveEpimorphism_of_mem_sheavesOnSite {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {fStar : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    {fInv : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint fInv fStar) (hLex : IsLeftExact fInv)
    (h1 : ∀ x : X _⦋0⦌, ULift.down (fStar.app (op ⦋0⦌) x) ∈ (sheavesOnSite J).obj (op ⦋0⦌))
    (c : C _⦋0⦌) {A : Type a} [Small.{u} A] (f : A → (pointSlice c) _⦋0⦌)
    (hf : generated f ∈ J.sieves c) (q : CoproductCone.{u, u + 1} f) :
    IsEffectiveEpimorphism (q.arrow.map fInv) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  let e := presheavesIso C
  have hP : IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
    isInfinityTopos_presheaves' C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := hP.quasicategory_ambient
  let : (presheafSlice.{u, u + 1} c).Quasicategory := quasicategory_simplicialOvercategory _
  have hPc := hP.connectivityAmbient
  have hlim : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ PresheafAmbient.presheaves.{u, u + 1} C,
      ∃ c, IsInfinityLimit p c := fun K _ p ↦ by
    obtain ⟨q, hq, hl⟩ := hPc.exists_isLimitDiagram K p
    exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 (by rwa [Equiv.apply_symm_apply])⟩
  have he : IsLeftExact e.hom := by
    let : (presheaves C).op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.hom))
  let F' := e.inv ≫ fInv
  have hAdj' : IsQuasicategoryLeftAdjoint F' (fStar ≫ e.hom) :=
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp [F']) (by simp)
  -- The connective–truncated factorization `u = p ∘ g` of the coproduct map.
  obtain ⟨z, g, p, hgp, hg, hp⟩ :=
    hP.exists_connective_truncated_factorization (n := -1) (by norm_num) q.arrow
  have hg' : IsEffectiveEpimorphism g := by
    rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, connectivityDegreeOfInt_natCast,
      isNConnective_coe_iff] at hg
    exact hg.1
  -- `p` is the monomorphism of the generated sieve.
  have hm := characteristicMono_isMonomorphism.{u, u + 1} f
  have hsub : subobjectsEquivSieve c (ofMonomorphism (characteristicMono.{u, u + 1} f) hm) =
      generated f :=
    (congrArg (subobjectsEquivSieve c) (characteristicMono_subobject f)).trans
      ((subobjectsEquivSieve c).apply_symm_apply _)
  obtain ⟨G, hG⟩ := exists_edge_overcategoryVertex (f := q.arrow) (g := p) (h := g) hgp
  have hGe : IsEffectiveEpimorphism G :=
    (isEffectiveEpimorphism_iff_map_sliceProjection _ hPc.exists_isInfinityColimit G).2
      ((isEffectiveEpimorphism_iff_of_areHomotopic hG).2 hg')
  obtain ⟨T⟩ := hGe.nonempty_edge_of_isTruncatedObject
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) _).1 hm)
    ⟨(q.factorization _ hm hsub).ofEq (overcategoryVertex_sliceArrow _).symm rfl⟩
  have hsupp : support c (overcategoryVertex p) = generated f := by
    refine le_antisymm (fun k hk ↦ ?_) ((generated_le_iff f _).2 fun α ↦ ?_)
    · obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective k
      rw [homotopyCategory_objEquiv_symm] at hk ⊢
      obtain ⟨k⟩ := hk
      rw [← hsub]
      exact ⟨k ≫ homMk T⟩
    · exact ⟨homMk (q.leg α) ≫ homMk (G.ofEq (overcategoryVertex_sliceArrow _) rfl)⟩
  -- The corresponding map of `presheaves C` is a covering monomorphism.
  let w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C := SSet.yonedaEquiv.symm p.edge ≫ e.hom
  have hw0 : edgeVertex w 0 = e.hom.app (op ⦋0⦌) z := by
    rw [← edge_δ_one, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg ULift.down p.src_eq
  have hw1 : edgeVertex w 1 = printedYonedaVertex c := by
    rw [← edge_δ_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg ULift.down p.tgt_eq
  have hwe : edgeOfMap w = (p.map e.hom).ofEq hw0.symm hw1.symm :=
    Edge.ext (by simp only [edgeOfMap, w, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hcor : CorrespondsToSieve (generated f) w := by
    refine ⟨hw1, fun v ↦ ⟨fun hv ↦ ?_, fun ⟨σ, h₀, h₁⟩ ↦ ?_⟩⟩
    · rw [← hsupp] at hv
      obtain ⟨k⟩ := hv
      exact exists_triangle_of_hom p k
    · rw [← hsupp]
      obtain ⟨E⟩ := nonempty_edge_of_triangle p σ
        (by rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]) h₁
      exact ⟨homMk E⟩
  have hwm : IsMonomorphism (edgeOfMap w) := by
    rw [hwe]
    exact (edge_ofEq_iff (fun _ _ k ↦ IsTruncatedMorphism (-1) k) _ _ _).2
      (IsLeftExact.isTruncatedMorphism_map (F := e.hom) he hlim (-1) p hp)
  -- `f^* p` is an equivalence, since every `f_* x` is local for `w`.
  have hIso : IsIso (homMk ((edgeOfMap w).map F')) := by
    refine (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj'
      (edgeOfMap w)).2 fun x ↦ ?_
    have hx := (mem_sheavesOnSite_iff J _).1 (h1 x) w ⟨hwm, c, generated f, hf, hcor⟩
    rw [show w = SSet.yonedaEquiv.symm (edgeOfMap w).edge from
      (Equiv.symm_apply_apply _ _).symm] at hx
    exact (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose (edgeOfMap w) _).1 hx
  have hpe : (edgeOfMap w).map F' = (p.map fInv).ofEq (congrArg (F'.app (op ⦋0⦌)) hw0).symm
      (congrArg (F'.app (op ⦋0⦌)) hw1).symm := by
    rw [hwe]; exact Edge.ext rfl
  rw [hpe] at hIso
  replace hIso := (edge_ofEq_iff (fun _ _ k ↦ IsIso (homMk k)) (p.map fInv) _ _).1 hIso
  exact (IsEffectiveEpimorphism.comp_monomorphism_iff_isIso
    hX.connectivityAmbient.exists_isInfinityColimit (hAdj.isEffectiveEpimorphism_map hLex hg')
    (IsLeftExact.isTruncatedMorphism_map (F := fInv) hLex hlim (-1) p hp)
    (((mapHomotopyCategory fInv).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory fInv).map hgp))).2 hIso

/-- **HTT Lemma 6.2.3.19.** Let `X` be an ∞-topos, `C` a small ∞-category with a Grothendieck
topology `J`, and `f_* : X ⟶ 𝒫(C)` a functor with a left exact left adjoint `f^*`. Then `f_*`
factors through `Shv(C) ⊆ 𝒫(C)` if and only if, for every family of arrows `C_α ⟶ C` which
generates a covering sieve, `f^*` carries the induced map `∐ j(C_α) ⟶ j(C)` to an effective
epimorphism of `X`. -/
theorem mem_sheavesOnSite_iff_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {fStar : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    {fInv : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint fInv fStar) (hLex : IsLeftExact fInv) :
    (∀ x : X _⦋0⦌, ULift.down (fStar.app (op ⦋0⦌) x) ∈ (sheavesOnSite J).obj (op ⦋0⦌)) ↔
      ∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
        ∀ q : CoproductCone.{u, u + 1} f, IsEffectiveEpimorphism (q.arrow.map fInv) :=
  ⟨fun h1 c _ f hf q ↦ isEffectiveEpimorphism_of_mem_sheavesOnSite J hX hAdj hLex h1 c f hf q,
    fun h2 x ↦ mem_sheavesOnSite_of_isEffectiveEpimorphism J hX hAdj hLex h2 x⟩


/-! ### The printed form of condition (2) -/

/-- Two colimit cocones with the same base have equivalent apexes. -/
theorem nonempty_iso_apex_of_isColimitDiagram {K D : SSet.{v}} [D.Quasicategory] {d : K ⟶ D}
    (q₁ q₂ : simplicialRightCone K ⟶ D) (h₁ : simplicialRightConeDiagram.app K ≫ q₁ = d)
    (h₂ : simplicialRightConeDiagram.app K ≫ q₂ = d) (hc₁ : IsColimitDiagram q₁)
    (hc₂ : IsColimitDiagram q₂) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q₂))) := by
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let v₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, h₁⟩
  let v₂ := (simplicialUndercategoryVertexEquiv d).symm ⟨q₂, h₂⟩
  have i₁ : IsInfinityColimit d v₁ := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (by simpa only [v₁, Equiv.apply_symm_apply] using hc₁)
  have i₂ : IsInfinityColimit d v₂ := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (by simpa only [v₂, Equiv.apply_symm_apply] using hc₂)
  let I₁ := (SimplicialMap.IsHInitial.of_isInitial i₁).isInitial_homotopyCategory.some
  let I₂ := (SimplicialMap.IsHInitial.of_isInitial i₂).isInitial_homotopyCategory.some
  have e := (mapHomotopyCategory (simplicialUndercategoryProjection d)).mapIso
    (I₁.uniqueUpToIso I₂)
  have p₁ := coneVertex_projection q₁ h₁
  have p₂ := coneVertex_projection q₂ h₂
  change HomotopyCategory.mk ((simplicialUndercategoryProjection d).app (op ⦋0⦌) v₁) ≅
    HomotopyCategory.mk ((simplicialUndercategoryProjection d).app (op ⦋0⦌) v₂) at e
  rw [p₁, p₂] at e
  exact ⟨e⟩

/-- An equivalence of vertices of a point slice is an equivalence of sources over the point. -/
theorem exists_iso_source_of_iso {D : SSet.{u}} {a b x : D _⦋0⦌} {f : Edge a x} {g : Edge b x}
    (i : HomotopyCategory.mk (overcategoryVertex f) ≅ HomotopyCategory.mk (overcategoryVertex g)) :
    ∃ j : HomotopyCategory.mk a ≅ HomotopyCategory.mk b, j.hom ≫ homMk g = homMk f := by
  let k := (overIso f).symm ≪≫ (overHomotopyFunctor x).mapIso i ≪≫ overIso g
  exact ⟨(Over.forget _).mapIso k, Over.w k.hom⟩

section Literal

variable {C : SSet.{u}} {c : C _⦋0⦌} {A : Type a} [Small.{u} A] {f : A → (pointSlice c) _⦋0⦌}
  {X : SSet.{u + 1}}

/-- A coproduct in `X` of the objects `F j(C_α)` together with the map to `F j(C)` induced by
the maps `F j(v_α)`. It is a cocone in the slice of `X` over `F j(C)` with the specified legs,
whose underlying cocone in `X` is a colimit. -/
structure ImageCoproductCone (f : A → (pointSlice c) _⦋0⦌)
    (F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X) where
  /-- The cocone in the slice over `F j(C)`. -/
  cone : simplicialRightCone _ ⟶ pointSlice (F.app (op ⦋0⦌) (representable.{u, u + 1} c))
  /-- Its legs are the images `F j(v_α)` of the Yoneda arrows. -/
  base : simplicialRightConeDiagram.app _ ≫ cone =
    yonedaDiagram.{u, u + 1} f ≫ HigherToposTheory.pointSliceMap F (representable.{u, u + 1} c)
  /-- The underlying cocone in `X` is a coproduct. -/
  colimit : IsColimitDiagram (cone ≫ simplicialOvercategoryProjection _)

/-- The coproduct as a vertex of the slice. -/
abbrev ImageCoproductCone.apex {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (Q : ImageCoproductCone f F) :=
  SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ Q.cone)

/-- The induced map `∐ F j(C_α) ⟶ F j(C)`. -/
abbrev ImageCoproductCone.arrow {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (Q : ImageCoproductCone f F) := sliceArrow Q.apex

/-- A left adjoint carries the coproduct of the Yoneda arrows to a coproduct. -/
def imageCone [C.Quasicategory] {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    {G : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (q : CoproductCone.{u, u + 1} f) : ImageCoproductCone f F where
  cone := q.cone ≫ HigherToposTheory.pointSliceMap F _
  base := by rw [← Category.assoc, q.base]
  colimit := by
    have e := congrArg (q.cone ≫ ·) (pointSliceMap_projection F (representable.{u, u + 1} c))
    simp only [← Category.assoc] at e
    exact (congrArg IsColimitDiagram e).mpr
      (hAdj.isColimitDiagram_comp _ q.isColimit_projection)

/-- The induced map of `imageCone` is `F` applied to the coproduct map of `𝒫(C)`. -/
theorem imageCone_arrow_edge [C.Quasicategory]
    {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    {G : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (q : CoproductCone.{u, u + 1} f) : (imageCone hAdj q).arrow.edge = (q.arrow.map F).edge := by
  change (sliceArrow (SSet.yonedaEquiv ((simplicialRightConePoint.app _ ≫ q.cone) ≫
    HigherToposTheory.pointSliceMap F _))).edge = _
  rw [SSet.yonedaEquiv_comp]
  exact sliceArrow_map F _

/-- Any two coproducts of the `F j(C_α)` give the same answer to the effective epimorphism
question. -/
theorem ImageCoproductCone.isEffectiveEpimorphism_iff [X.Quasicategory]
    {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X} (Q₁ Q₂ : ImageCoproductCone f F) :
    IsEffectiveEpimorphism Q₁.arrow ↔ IsEffectiveEpimorphism Q₂.arrow := by
  let : (pointSlice (F.app (op ⦋0⦌) (representable.{u, u + 1} c))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨i⟩ := nonempty_iso_apex_of_isColimitDiagram Q₁.cone Q₂.cone Q₁.base Q₂.base
    (isColimitDiagram_of_isColimitDiagram_comp_projection _ _ Q₁.colimit)
    (isColimitDiagram_of_isColimitDiagram_comp_projection _ _ Q₂.colimit)
  change HomotopyCategory.mk Q₁.apex ≅ HomotopyCategory.mk Q₂.apex at i
  rw [← overcategoryVertex_sliceArrow Q₁.apex, ← overcategoryVertex_sliceArrow Q₂.apex] at i
  obtain ⟨j, hj⟩ := exists_iso_source_of_iso i
  exact isEffectiveEpimorphism_iff_of_areHomotopic
    (areHomotopic_of_commSq j (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, hj]))

end Literal

/-- **HTT Lemma 6.2.3.19, in the printed form of (2).** Let `X` be an ∞-topos, `C` a small
∞-category with a Grothendieck topology `J`, and `f_* : X ⟶ 𝒫(C)` a functor with a left exact
left adjoint `f^*`. Then `f_*` factors through `Shv(C) ⊆ 𝒫(C)` if and only if, for every family
of arrows `v_α : C_α ⟶ C` which generates a covering sieve, the map `∐ f^* j(C_α) ⟶ f^* j(C)`
induced by the `f^* j(v_α)`, from any coproduct in `X`, is an effective epimorphism. Such a
coproduct exists (`imageCone`). -/
theorem mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {fStar : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    {fInv : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint fInv fStar) (hLex : IsLeftExact fInv) :
    (∀ x : X _⦋0⦌, ULift.down (fStar.app (op ⦋0⦌) x) ∈ (sheavesOnSite J).obj (op ⦋0⦌)) ↔
      ∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
        ∀ Q : ImageCoproductCone f fInv, IsEffectiveEpimorphism Q.arrow := by
  let : X.Quasicategory := hX.quasicategory_ambient
  rw [mem_sheavesOnSite_iff_isEffectiveEpimorphism J hX hAdj hLex]
  refine forall_congr' fun c ↦ forall_congr' fun A ↦ forall_congr' fun f ↦
    imp_congr_right fun _ ↦ ?_
  have key (q : CoproductCone.{u, u + 1} f) :
      IsEffectiveEpimorphism (q.arrow.map fInv) ↔ IsEffectiveEpimorphism (imageCone hAdj q).arrow :=
    isEffectiveEpimorphism_iff_of_areHomotopic (by rw [imageCone_arrow_edge]; exact .refl _)
  exact ⟨fun h Q ↦ ((imageCone hAdj (coproductCone f)).isEffectiveEpimorphism_iff Q).1
    ((key _).1 (h _)), fun h q ↦ (key q).2 (h _)⟩

/-- The ∞-category of presheaves on a small ∞-category is an ∞-topos. -/
theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
  isInfinityTopos_presheaves' C

end
end HigherToposTheory.SheafPushforwardCriterion
