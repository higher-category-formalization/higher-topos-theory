module

public import HigherToposTheory.Chapter7.BandedGerbeLemma
public import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
public import HigherToposTheory.Chapter7.RelativeBandFunctor

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
-- `import all` on `BandedGerbeCompatibility` is used solely to unfold the `inducedSliceEnd` field
-- of the non-`@[expose]` constructor `bandedGerbeEMInputOfPureProp72212`.
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-!
# Identity-band equivalence reflection for `n`-gerbes (forward `hmatch` sublemma for HTT Lemma 7.2.2.25)

Proves the self-contained equivalence-reflection theorem for morphisms of banded `n`-gerbes
(uniformly for all `n = m + 1 ≥ 1`, retaining the `n = 1` fixed abelian band case and arbitrary
`n = 1` group band case) isolated for the forward direction of the predicate-matching step
(`hmatch`) in HTT Lemma 7.2.2.25.

## Main results

1. **Section 1 (`PointedLifts`) — Pointing the target gerbe by `f ∘ u`:**
   - `exists_pointedLift_of_hom`: for any arrow `u : 1_X ⟶ K` from a final object to an `n`-gerbe
     `K`, any `n`-gerbe `x`, and any homotopy class `f : K ⟶ x` in `hX`, there exist an arrow
     `g : 1_X ⟶ x` (representing `f ∘ u`) and a morphism `α : u ⟶ g` in `h(EM_n(X))` whose target
     projection in `hX` equals `f`.
2. **Section 2 (`EMInputReflection`) — `hchar` classifying-class identification and reflection:**
   - `map_eq_classifyingIso_of_homPred`: under `BandedGerbeEMInput`, whenever `f` satisfies the
     identity-band predicate `inp.homPred f` (`inp.inducedSliceEnd f = 𝟙 _`), the pointed homotopy-group
     equivalence `Φ = h(F) ⋙ nerveHomotopyEquiv` sends every pointed lift `α : u ⟶ g` of `f` to
     the isomorphism `inp.classifyingIso_u.hom ≫ (inp.classifyingIso_g g h hy).inv`.
   - `isIso_of_bandedGerbeEMInput_homPred`: reflects `IsIso` across `Φ` and projects to `IsIso f`
     in `X.HomotopyCategory`.
   - `isIso_of_isIso_bandedGerbeEMInput_inducedSliceEnd`: general automorphism strengthening —
     whenever `U` reflects isomorphisms and `inp.inducedSliceEnd f` is an isomorphism, `IsIso f`.
3. **Section 3 (`UnconditionalReflection`) — Unconditional `n`-gerbe equivalence reflection (`n ≥ 1`):**
   - `isIso_of_inducedSliceEndOfBanding_eq_id_grp` (`n = 1`, `Grp(Disc(X))`),
   - `isIso_of_inducedSliceEndOfBanding_eq_id_commGrp` (`n = m + 2 ≥ 2`, `CommGrp(Disc(X))`),
   - `isIso_of_inducedSliceEndOfBanding_eq_id` (uniform `n = m + 1 ≥ 1`, retaining `n = 1` with
     abelian `A_comm : CommGrp(Disc(X))`),
   - `isIso_of_inducedSliceEndOfBanding_eq_id_canonical` (specialized to
     `canonicalGerbeBandingOfPointIso`, matching `BandedGerbeLemma`), and
   - `isIso_of_isIso_inducedSliceEndOfBanding` (uniform `n = m + 1 ≥ 1` automorphism reflection).
4. **Section 4 (`ForwardHMatchBridge`) — Direct bridge to `BandedGerbeMappingEquivalence` and
   `RelativeBandFunctor`:**
   - `cartesianMorphisms_postcompCartSquare_iff_isIso`: for any slice morphism
     `φ : f_slice ⟶ Ph'.functor g_slice` in `h(C_{/S})`, `postcompCartSquare α g_slice b Ph' φ`
     is Cartesian over `arrowEndpoint C 1` (a pullback square) if and only if `IsIso φ`.
   - `cartesianMorphisms_postcompCartSquare_of_inducedSliceEndOfBanding_eq_id` and
     `isPullbackSquareComponent_postcompCartSquare_of_inducedSliceEndOfBanding_eq_id`: if `φ`
     induces the identity on the band in the slice `∞`-topos `X_{/S}`, then `IsIso φ` and
     `postcompCartSquare α g_slice b Ph' φ` is automatically a pullback square (Level 2 of Hub
     `#3662`).
   - `existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso` and
     `isBandedPullbackSquareComponent_postcompCartSquare_iff_of_inducedSliceEndOfBanding_eq_id`:
     lifts `postcompCartSquare φ` uniquely into `Gerb_{m+1}(X)` and reduces the Level 3 predicate
     `isBandedPullbackSquareComponent` directly to the fixed-band equation of
     `RelativeBandFunctor.isFixedBandComponent_over_iff`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint componentSubcomplex
    exists_edge_of_homotopyCategory_hom hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeIdentityEquivalence

noncomputable section

/-! ## Section 1: Pointing a target `n`-gerbe by `f ∘ u` and lifting `f` to `EM_n(X)` -/

section PointedLifts

variable {X : SSet.{u}} [X.Quasicategory]

/-- Given an arrow `u : 1_X ⟶ K` from a final object to an `n`-gerbe `K`, an `n`-gerbe `x`, and
any morphism `f : K ⟶ x` in `hX`, point `x` by `g ≈ f ∘ u : 1_X ⟶ x` and construct a morphism
`α : u ⟶ g` in `h(EM_n(X))` whose image under target evaluation `EM_n(X) ⟶ X` equals `f` (with the
exact endpoint transports matching `BandedGerbeEMInput.pullback_compat`). -/
theorem exists_pointedLift_of_hom {n : ℕ}
    (u : ArrowShape.{u} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe n x)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) :
    ∃ (g : ArrowShape.{u} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
      (hy : targetPoint ≫ g = SSet.const x)
      (α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
        HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
          (by rw [hy, SSet.yonedaEquiv_const]; exact hx))),
      eqToHom ((congrArg HomotopyCategory.mk
            (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
            (BandedGerbeMappingSpaces.mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1)).map α ≫
        eqToHom ((BandedGerbeMappingSpaces.mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
            ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
              (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
              (by rw [hy, SSet.yonedaEquiv_const])))) = f := by
  let c_f : π₀ (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ u))
      (SSet.yonedaEquiv (SSet.const x))) :=
    (leftMappingSpaceComponentsEquiv _ _).symm
      (f ≫ eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const x).symm))
  have htriv : trivialKanFibrations (UndercategoryMappingFiber.terminalComparison u (SSet.const x)) :=
    trivialKanFibrations_terminalComparison u (SSet.const x)
  have hrlp : (monomorphisms SSet.{u}).rlp
      (UndercategoryMappingFiber.terminalComparison u (SSet.const x)) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  let : (CompositionSpace u (SSet.const x)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ u))
      (SSet.yonedaEquiv (SSet.const x))).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
  have hinv : HasSimplicialHomotopyInverse
      (UndercategoryMappingFiber.terminalComparison u (SSet.const x)) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp
  obtain ⟨c_z, hc_z⟩ := (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hinv).2 c_f
  obtain ⟨z, rfl⟩ := π₀.mk_surjective c_z
  let v : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))
        (SSet.yonedaEquiv (SSet.const x)) :=
    SSet.yonedaEquiv.symm z ≫ precompositionMap u (SSet.const x)
  obtain ⟨g, h, hy, hv⟩ := exists_eq_originalPoint u (SSet.const x) v
  have hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)) := by
    rw [hy, SSet.yonedaEquiv_const]
    exact hx
  let z_fib : (Δ[0] : SSet.{u}) ⟶
      pullback (precompositionMap u (targetPoint ≫ g))
        (UndercategoryMappingFiber.originalPoint u g h) :=
    pullback.lift (SSet.yonedaEquiv.symm z ≫ eqToHom (by rw [hy])) (𝟙 (Δ[0] : SSet.{u})) (by
      have hnat : ∀ (y₁ y₂ : (Δ[0] : SSet.{u}) ⟶ X) (hy' : y₁ = y₂),
          eqToHom (by rw [hy']) ≫ precompositionMap u y₁ =
            precompositionMap u y₂ ≫ eqToHom (by rw [hy']) := by
        rintro _ _ rfl
        simp
      rw [Category.assoc, hnat (targetPoint ≫ g) (SSet.const x) hy, ← Category.assoc]
      change v ≫ eqToHom (by rw [hy]) = 𝟙 _ ≫ UndercategoryMappingFiber.originalPoint u g h
      rw [hv, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp])
  let w : (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)) _⦋0⦌ :=
    SSet.yonedaEquiv (z_fib ≫ (precompositionFiberIso u g h).hom)
  have hcomp_w : undercategoryComponentMap u (SSet.const x) g h hy (π₀.mk w) = π₀.mk z := by
    unfold undercategoryComponentMap
    rw [mapπ₀_mk]
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    dsimp only [w]
    rw [Equiv.symm_apply_apply, Category.assoc, ← Category.assoc (precompositionFiberIso u g h).hom,
      Iso.hom_inv_id, Category.id_comp, ← Category.assoc, pullback.lift_fst, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  let α := undercategoryPiZeroEquivEMHom u g ht hu h hg (π₀.mk w)
  refine ⟨g, h, hy, α, ?_⟩
  have htgt := target_undercategoryPiZeroEquivEMHom u g (SSet.const x) ht hu h hy hg (π₀.mk w)
  have htgt' := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const x))) htgt
  rw [hcomp_w, hc_z] at htgt'
  dsimp only [c_f] at htgt'
  rw [Equiv.apply_symm_apply, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at htgt'
  simpa only [α, Category.assoc, eqToHom_trans] using htgt'.symm

end PointedLifts

/-! ## Section 2: `hchar` classifying-class identification and equivalence reflection from `BandedGerbeEMInput` -/

section EMInputReflection

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- `constantSliceHomEquiv` respects composition of endomorphisms of `k × A` in `h(X_{/k})`. -/
theorem constantSliceHomEquiv_comp (hX : IsInfinityTopos.{u, u + 1} X)
    {k A : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hA : IsTruncatedObject 0 A)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (α β : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
      HomotopyCategory.mk (overcategoryVertex πA₁)) :
    constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ (α ≫ β) =
      constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ α ≫
        constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ β := by
  apply (bijective_comp_snd_of_isNConnectiveObject_one hX hk hA hqA hlimA hA₁ hA₂).1
  dsimp only
  rw [constantSliceHomEquiv_spec, sliceSourceHom_comp, Category.assoc,
    ← Category.assoc (homMk πA₂), constantSliceHomEquiv_spec, Category.assoc,
    constantSliceHomEquiv_spec]

/-- If an endomorphism `α : k × A ⟶ k × A` in `h(X_{/k})` is an isomorphism, then its restriction
`constantSliceHomEquiv α : A ⟶ A` in `hX` is an isomorphism. -/
theorem isIso_constantSliceHomEquiv_of_isIso (hX : IsInfinityTopos.{u, u + 1} X)
    {k A : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hA : IsTruncatedObject 0 A)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (α : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
      HomotopyCategory.mk (overcategoryVertex πA₁)) [IsIso α] :
    IsIso (constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ α) := by
  let e := constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂
  refine ⟨⟨e (inv α), ?_, ?_⟩⟩
  · rw [← constantSliceHomEquiv_comp, IsIso.hom_inv_id, constantSliceHomEquiv_id]
  · rw [← constantSliceHomEquiv_comp, IsIso.inv_hom_id, constantSliceHomEquiv_id]

/-- **Forward `hchar` classifying-class identification (from HTT Lemma 7.2.2.24):**
Given `inp : BandedGerbeEMInput` and a pointed lift `(g, h, hy, α)` of `f : K ⟶ x`, if `f`
induces the identity endomorphism (`inp.inducedSliceEnd f = 𝟙 _`), then the homotopy-group functor
`Φ = h(inp.F) ⋙ nerveHomotopyEquiv` sends `α` to the isomorphism
`inp.classifyingIso_u.hom ≫ (inp.classifyingIso_g g h hy).inv`. -/
theorem map_eq_classifyingIso_of_homPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U)
    (g : ArrowShape.{u + 1} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hy : targetPoint ≫ g = SSet.const x)
    (α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
      HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx)))
    (hf : inp.inducedSliceEnd (eqToHom ((congrArg HomotopyCategory.mk
            (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
            (BandedGerbeMappingSpaces.mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α ≫
        eqToHom ((BandedGerbeMappingSpaces.mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
            ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
              (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
              (by rw [hy, SSet.yonedaEquiv_const]))))) = 𝟙 _) :
    (SSet.mapHomotopyCategory inp.F ⋙ (nerveHomotopyEquiv 𝒢).functor).map α =
      inp.classifyingIso_u.hom ≫ (inp.classifyingIso_g g h hy).inv := by
  rw [constantSliceEnd_eq_id_iff hX (isNConnectiveObject_one_of_isGerbe_succ hu)
    (isTruncatedObject_zero_val A) hqA hlimA hA₁ hA₂] at hf
  rw [inp.pullback_compat g h hy α] at hf
  have hid_val : (𝟙 (HomotopyCategory.mk A.val) : HomotopyCategory.mk A.val ⟶ _) =
      discreteHomVal (𝟙 (HomotopyCategory.mk A : discreteObjectsCategory X)) :=
    ((SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map_id (HomotopyCategory.mk A)).symm
  rw [hid_val] at hf
  have hdisc := bijective_discreteHomVal.1 hf
  have hU : U.map (inp.classifyingIso_u.inv ≫
      (SSet.mapHomotopyCategory inp.F ⋙ (nerveHomotopyEquiv 𝒢).functor).map α ≫
      (inp.classifyingIso_g g h hy).hom) = U.map (𝟙 inp.A_obj) := by
    rw [U.map_id]
    have h1 := congrArg (inp.U_A_iso.hom ≫ · ≫ inp.U_A_iso.inv) hdisc
    simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc, Category.id_comp] using h1
  have hG := U.map_injective hU
  have h2 := congrArg (inp.classifyingIso_u.hom ≫ · ≫ (inp.classifyingIso_g g h hy).inv) hG
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc, Category.id_comp] using h2

/-- **Equivalence reflection from `BandedGerbeEMInput` (identity-band case):**
If a morphism `f : K ⟶ x` of `n`-gerbes satisfies `inp.inducedSliceEnd f = 𝟙 _`,
then `f` is an isomorphism in `X.HomotopyCategory` (an equivalence in `X`). -/
theorem isIso_of_bandedGerbeEMInput_homPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf : inp.inducedSliceEnd f = 𝟙 _) :
    IsIso f := by
  obtain ⟨g, h, hy, α, hα⟩ := exists_pointedLift_of_hom u x ht hu hx f
  let Φ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).HomotopyCategory ⥤ 𝒢 :=
    SSet.mapHomotopyCategory inp.F ⋙ (nerveHomotopyEquiv 𝒢).functor
  have hΦ_eq : Φ.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      inp.isEquiv.isEquivalence_mapHomotopyCategory (nerveHomotopyEquiv 𝒢).isEquivalence_functor
  have hmap : Φ.map α = inp.classifyingIso_u.hom ≫ (inp.classifyingIso_g g h hy).inv :=
    map_eq_classifyingIso_of_homPred hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U inp g h hy α
      (hα.symm ▸ hf)
  have hIsoΦ : IsIso (Φ.map α) := by
    rw [hmap]
    infer_instance
  have : IsIso α := isIso_of_reflects_iso α Φ
  rw [← hα]
  infer_instance

/-- **Equivalence reflection from `BandedGerbeEMInput` (general automorphism case):**
Whenever `U : 𝒢 ⥤ Disc(X)` reflects isomorphisms and `inp.inducedSliceEnd f` is an isomorphism in
`h(X_{/K})`, the morphism `f : K ⟶ x` is an isomorphism in `X.HomotopyCategory`. -/
theorem isIso_of_isIso_bandedGerbeEMInput_inducedSliceEnd
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful] [U.ReflectsIsomorphisms]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf : IsIso (inp.inducedSliceEnd f)) :
    IsIso f := by
  obtain ⟨g, h, hy, α, hα⟩ := exists_pointedLift_of_hom u x ht hu hx f
  let Φ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).HomotopyCategory ⥤ 𝒢 :=
    SSet.mapHomotopyCategory inp.F ⋙ (nerveHomotopyEquiv 𝒢).functor
  have hΦ_eq : Φ.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      inp.isEquiv.isEquivalence_mapHomotopyCategory (nerveHomotopyEquiv 𝒢).isEquivalence_functor
  have hIsoConst : IsIso (constantSliceHomEquiv hX (isNConnectiveObject_one_of_isGerbe_succ hu)
      (isTruncatedObject_zero_val A) hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ (inp.inducedSliceEnd f)) :=
    isIso_constantSliceHomEquiv_of_isIso hX (isNConnectiveObject_one_of_isGerbe_succ hu)
      (isTruncatedObject_zero_val A) hqA hlimA hA₁ hA₂ (inp.inducedSliceEnd f)
  have hcompat := inp.pullback_compat g h hy α
  dsimp only at hcompat
  rw [hα] at hcompat
  rw [hcompat] at hIsoConst
  let mDisc : (HomotopyCategory.mk A : discreteObjectsCategory X) ⟶ HomotopyCategory.mk A :=
    inp.U_A_iso.inv ≫
      U.map (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) ≫
      inp.U_A_iso.hom
  have hIsoDisc : IsIso mDisc := by
    obtain ⟨⟨inv_val, hinv_l, hinv_r⟩⟩ := hIsoConst
    obtain ⟨nDisc, hnDisc⟩ :=
      (bijective_discreteHomVal (Z := HomotopyCategory.mk A) (t := A)).2 inv_val
    refine ⟨⟨nDisc, ?_, ?_⟩⟩
    · apply (bijective_discreteHomVal (Z := HomotopyCategory.mk A) (t := A)).1
      change (SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map (mDisc ≫ nDisc) =
        (SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map (𝟙 _)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      change discreteHomVal mDisc ≫ discreteHomVal nDisc = 𝟙 _
      rw [hnDisc]
      exact hinv_l
    · apply (bijective_discreteHomVal (Z := HomotopyCategory.mk A) (t := A)).1
      change (SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map (nDisc ≫ mDisc) =
        (SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map (𝟙 _)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      change discreteHomVal nDisc ≫ discreteHomVal mDisc = 𝟙 _
      rw [hnDisc]
      exact hinv_r
  have hIsoU : IsIso (U.map (inp.classifyingIso_u.inv ≫ Φ.map α ≫
      (inp.classifyingIso_g g h hy).hom)) := by
    have h1 : U.map (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) =
        inp.U_A_iso.hom ≫ mDisc ≫ inp.U_A_iso.inv := by
      dsimp only [mDisc]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rw [h1]
    infer_instance
  have hIsoConj : IsIso (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) :=
    isIso_of_reflects_iso _ U
  have hIsoΦ : IsIso (Φ.map α) := by
    have h1 : Φ.map α = inp.classifyingIso_u.hom ≫
        (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) ≫
        (inp.classifyingIso_g g h hy).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rw [h1]
    infer_instance
  have : IsIso α := isIso_of_reflects_iso α Φ
  rw [← hα]
  infer_instance

end EMInputReflection

/-! ## Section 3: Unconditional equivalence reflection for banded `n`-gerbes (`n = m + 1 ≥ 1`) -/

section UnconditionalReflection

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem isMonHom_inv_of_isIso {C : Type*} [Category* C] [MonoidalCategory C]
    {a b : C} [MonObj a] [MonObj b] (f : a ⟶ b) [IsIso f] [hf : IsMonHom f] :
    IsMonHom (inv f) where
  one_hom := by
    apply (cancel_mono f).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hf.one_hom]
  mul_hom := by
    apply (cancel_mono f).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, hf.mul_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, IsIso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]

private theorem reflectsIsomorphisms_grpForget {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] :
    (Grp.forget C).ReflectsIsomorphisms where
  reflects {a b} f hf := by
    let fC : a.X ⟶ b.X := (Grp.forget C).map f
    let : IsIso fC := hf
    let : IsMonHom fC := f.hom.isMonHom_hom
    let : IsMonHom (inv fC) := isMonHom_inv_of_isIso fC
    refine ⟨⟨Grp.homMk' (Mon.Hom.mk (inv fC)), ?_, ?_⟩⟩
    · apply (Grp.forget C).map_injective
      exact IsIso.hom_inv_id fC
    · apply (Grp.forget C).map_injective
      exact IsIso.inv_hom_id fC

private theorem reflectsIsomorphisms_commGrpForget {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [BraidedCategory C] :
    (CommGrp.forget C).ReflectsIsomorphisms := by
  let : (Grp.forget C).ReflectsIsomorphisms := reflectsIsomorphisms_grpForget
  change (CommGrp.forget₂Grp C ⋙ Grp.forget C).ReflectsIsomorphisms
  infer_instance

private theorem inducedSliceEndOfBanding_castGrpObj'
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {G₁ G₂ : GrpObj (HomotopyCategory.mk A.val)} (hG : G₁ = G₂)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) K}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (bandK : @GerbeBanding X _ hX _ m K A G₂ _ hqA hlimA _ _ hA₁ hA₂)
    (bandx : @GerbeBanding X _ hX _ m x A G₂ _ hqAx hlimAx _ _ hAx₁ hAx₂)
    (f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk x) :
    @inducedSliceEndOfBanding X _ hX _ m K x A G₁ _ hqA hlimA _ _ hA₁ hA₂ _ hqAx hlimAx _ _ hAx₁ hAx₂
      (hG.symm ▸ bandK) (hG.symm ▸ bandx) f =
    @inducedSliceEndOfBanding X _ hX _ m K x A G₂ _ hqA hlimA _ _ hA₁ hA₂ _ hqAx hlimAx _ _ hAx₁ hAx₂
      bandK bandx f := by
  subst hG; rfl

/-- **Unconditional equivalence reflection for `1`-gerbes with arbitrary group band `A_obj : Grp(Disc(X))`:**
if a morphism `f : K ⟶ x` from a pointed `1`-gerbe `u : 1_X ⟶ K` to a `1`-gerbe `x` induces the
identity on the band (`inducedSliceEndOfBanding ... bandK bandx f = 𝟙 _`), then `IsIso f` in `hX`. -/
theorem isIso_of_inducedSliceEndOfBanding_eq_id_grp
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe 1 x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : Grp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 x A hqAx hlimAx hAx₁ hAx₂)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f = 𝟙 _) :
    IsIso f := by
  obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
      U_A_iso)
  let inp := bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
    hqAx hlimAx hAx₁ hAx₂ (Grp (discreteObjectsCategory X))
    (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_obj U_A_iso
    (hG.symm ▸ bandK) (hG.symm ▸ bandx)
  refine isIso_of_bandedGerbeEMInput_homPred hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
    (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X)) inp f ?_
  have hEq : inp.inducedSliceEnd f =
      (letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
       inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) :=
    inducedSliceEndOfBanding_castGrpObj' hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
      bandK bandx f
  rw [hEq]
  exact hf

/-- **Unconditional equivalence reflection for `(m + 2)`-gerbes (`n ≥ 2`) with abelian band
`A_obj : CommGrp(Disc(X))`:** if `inducedSliceEndOfBanding ... bandK bandx f = 𝟙 _`, then
`IsIso f` in `hX`. -/
theorem isIso_of_inducedSliceEndOfBanding_eq_id_commGrp
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 2) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) x A hqAx hlimAx hAx₁ hAx₂)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f = 𝟙 _) :
    IsIso f := by
  obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput hX m
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ = CommGrp.forget _)
        A_obj)
      U_A_iso)
  let inp := bandedGerbeEMInputOfPureProp72212 hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
    hqAx hlimAx hAx₁ hAx₂ (CommGrp (discreteObjectsCategory X))
    (CommGrp.forget (discreteObjectsCategory X))
    (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_obj U_A_iso
    (hG.symm ▸ bandK) (hG.symm ▸ bandx)
  refine isIso_of_bandedGerbeEMInput_homPred hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
    (CommGrp (discreteObjectsCategory X)) (CommGrp.forget (discreteObjectsCategory X)) inp f ?_
  have hEq : inp.inducedSliceEnd f =
      (letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
       inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) :=
    inducedSliceEndOfBanding_castGrpObj' hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
      bandK bandx f
  rw [hEq]
  exact hf

/-- **Uniform unconditional equivalence reflection for banded `n`-gerbes (`n = m + 1 ≥ 1`,
retaining the `n = 1` fixed abelian band case):**
Let `X` be an `∞`-topos, `n = m + 1 ≥ 1`, `A_comm` an abelian group object of `Disc(X)`,
`u : 1_X ⟶ K` a pointed `n`-gerbe with banding `bandK`, and `x` an `n`-gerbe with banding `bandx`.
If `f : K ⟶ x` induces the identity on `K × A` (`inducedSliceEndOfBanding ... bandK bandx f = 𝟙 _`),
then `f` is an equivalence (`IsIso f` in `X.HomotopyCategory`). -/
theorem isIso_of_inducedSliceEndOfBanding_eq_id
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m (SSet.yonedaEquiv (targetPoint ≫ u)) A hqK hlimK hK₁ hK₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f = 𝟙 _) :
    IsIso f := by
  cases m with
  | zero =>
    exact isIso_of_inducedSliceEndOfBanding_eq_id_grp hX u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ A_comm.toGrp U_A_iso bandK bandx f hf
  | succ k =>
    exact isIso_of_inducedSliceEndOfBanding_eq_id_commGrp hX k u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ A_comm U_A_iso bandK bandx f hf

/-- **Direct specialization to the canonical derived banding of `K(A, n)` from `BandedGerbeLemma`:**
matches the exact hypothesis signature of
`BandedGerbeLemma.hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24`. -/
theorem isIso_of_inducedSliceEndOfBanding_eq_id_canonical
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (piK : SphereHomotopyGroupData hX m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback (SSet.const (SSet.yonedaEquiv (sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
        (edgeOfArrowShape u) piK Pu iso_u hiso_u
      inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f = 𝟙 _) :
    IsIso f := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let bandK := canonicalGerbeBandingOfPointIso hX m ht hu A A_comm U_A_iso hqK hlimK hK₁ hK₂
    (edgeOfArrowShape u) piK Pu iso_u hiso_u
  exact isIso_of_inducedSliceEndOfBanding_eq_id hX m u x ht hu hx A A_comm U_A_iso hqK hlimK hK₁
    hK₂ hqx hlimx hx₁ hx₂ bandK bandx f hf

/-- **General automorphism strengthening (uniform `n = m + 1 ≥ 1`):**
Any morphism `f : K ⟶ x` from a pointed `n`-gerbe to an `n`-gerbe whose induced map
`inducedSliceEndOfBanding ... bandK bandx f` on `K × A` is an isomorphism (not only `𝟙 _`) is
already an equivalence (`IsIso f` in `X.HomotopyCategory`). -/
theorem isIso_of_isIso_inducedSliceEndOfBanding
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m (SSet.yonedaEquiv (targetPoint ≫ u)) A hqK hlimK hK₁ hK₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    (f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x)
    (hf :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      IsIso (inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f)) :
    IsIso f := by
  cases m with
  | zero =>
    obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
    have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A A_comm.toGrp
      (eqToIso_refl_trans_hom
        (Functor.congr_obj
          (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_comm.toGrp)
        U_A_iso)
    let : (Grp.forget (discreteObjectsCategory X)).ReflectsIsomorphisms :=
      reflectsIsomorphisms_grpForget
    let inp := bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ (Grp (discreteObjectsCategory X))
      (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_comm.toGrp U_A_iso
      (hG.symm ▸ bandK) (hG.symm ▸ bandx)
    refine isIso_of_isIso_bandedGerbeEMInput_inducedSliceEnd hX 0 u x ht hu hx A hqK hlimK hK₁ hK₂
      (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X)) inp f ?_
    have hEq : inp.inducedSliceEnd f =
        (letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
         inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f) :=
      inducedSliceEndOfBanding_castGrpObj' hX A hG hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂
        bandK bandx f
    rw [hEq]
    exact hf
  | succ k =>
    obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput hX k
    have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_comm)
      (eqToIso_refl_trans_hom
        (Functor.congr_obj
          (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ = CommGrp.forget _)
          A_comm)
        U_A_iso)
    let : (CommGrp.forget (discreteObjectsCategory X)).ReflectsIsomorphisms :=
      reflectsIsomorphisms_commGrpForget
    let inp := bandedGerbeEMInputOfPureProp72212 hX (k + 1) u x ht hu hx A hqK hlimK hK₁ hK₂
      hqx hlimx hx₁ hx₂ (CommGrp (discreteObjectsCategory X))
      (CommGrp.forget (discreteObjectsCategory X))
      (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_comm U_A_iso
      (hG.symm ▸ bandK) (hG.symm ▸ bandx)
    refine isIso_of_isIso_bandedGerbeEMInput_inducedSliceEnd hX (k + 1) u x ht hu hx A hqK hlimK
      hK₁ hK₂ (CommGrp (discreteObjectsCategory X)) (CommGrp.forget (discreteObjectsCategory X))
      inp f ?_
    have hEq : inp.inducedSliceEnd f =
        (letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
         inducedSliceEndOfBanding hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx f) :=
      inducedSliceEndOfBanding_castGrpObj' hX A hG hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂
        bandK bandx f
    rw [hEq]
    exact hf

end UnconditionalReflection

/-! ## Section 4: Direct forward `hmatch` bridge to `BandedGerbeMappingEquivalence` and `RelativeBandFunctor` -/

section ForwardHMatchBridge

section QuasicategorySliceBridge

variable {C : SSet.{u}} [C.Quasicategory] {S Y : C _⦋0⦌}

omit [C.Quasicategory] in
/-- `cartesianSquareEdge g_slice b Ph'` is a Cartesian edge over `arrowEndpoint C 1` (i.e., a
pullback square in `C`). -/
theorem isCartesianEdge_cartesianSquareEdge
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    IsCartesianEdge (arrowEndpoint C 1)
      (SSet.yonedaEquiv.symm (cartesianSquareEdge g_slice b Ph').edge) := by
  change IsCartesianEdge (arrowEndpoint C 1)
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge g_slice ≫ Ph'.square)))
  rw [Equiv.symm_apply_apply]
  exact Ph'.isCartesianEdge_square g_slice

/-- `homMk (cartesianSquareEdge g_slice b Ph')` belongs to `cartesianMorphisms (arrowEndpoint C 1)`. -/
theorem cartesianMorphisms_cartesianSquareEdge
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    letI : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
    cartesianMorphisms (arrowEndpoint C 1) (homMk (cartesianSquareEdge g_slice b Ph')) := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact (cartesianMorphisms_homMk_iff (cartesianSquareEdge g_slice b Ph')).2
    (isCartesianEdge_cartesianSquareEdge g_slice b Ph')

set_option backward.isDefEq.respectTransparency false in
/-- **Forward Cartesian lifting for `postcompCartSquare`:**
If `φ : f_slice ⟶ Ph'.functor g_slice` is an isomorphism in `h(C_{/S})`, then
`postcompCartSquare α g_slice b Ph' φ` is Cartesian over `arrowEndpoint C 1` (a pullback square). -/
theorem cartesianMorphisms_postcompCartSquare_of_isIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice))
    (hφ : IsIso φ) :
    letI : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
    cartesianMorphisms (arrowEndpoint C 1) (postcompCartSquare α g_slice b Ph' φ) := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  unfold postcompCartSquare
  rw [cartesianMorphisms_isIso_comp_iff, cartesianMorphisms_isIso_comp_iff]
  exact cartesianMorphisms_cartesianSquareEdge g_slice b Ph'

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianMorphisms_overcategoryArrow_of_postcompCartSquare
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice))
    (hcart :
      letI : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
      cartesianMorphisms (arrowEndpoint C 1) (postcompCartSquare α g_slice b Ph' φ)) :
    letI : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
    cartesianMorphisms (arrowEndpoint C 1)
      ((SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ) := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  unfold postcompCartSquare at hcart
  rwa [cartesianMorphisms_isIso_comp_iff,
    cartesianMorphisms_comp_iff (cartesianMorphisms_cartesianSquareEdge g_slice b Ph')] at hcart

omit [C.Quasicategory] in
private theorem isIso_arrowEndpoint_one_overcategoryArrow
    {x y : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : Edge x y) :
    IsIso ((SSet.mapHomotopyCategory (arrowEndpoint C 1)).map
      ((SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map (homMk e))) := by
  have hconst : ((e.map (overcategoryArrow (SSet.const S))).map (arrowEndpoint C 1)).edge =
      (Edge.id S).edge := by
    rw [Edge.map_edge, Edge.map_edge]
    have h1 : (arrowEndpoint C 1).app (op ⦋1⦌)
        ((overcategoryArrow (SSet.const S)).app (op ⦋1⦌) e.edge) =
        (SSet.const S : simplicialOvercategory (SSet.const S) ⟶ C).app (op ⦋1⦌) e.edge :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryArrow_arrowEndpoint_one S) (op ⦋1⦌)) e.edge
    rw [h1, SSet.const_app]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map f.op S) (Subsingleton.elim _ _)
  have hmap1 : (SSet.mapHomotopyCategory (arrowEndpoint C 1)).map
      ((SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map (homMk e)) =
      homMk ((e.map (overcategoryArrow (SSet.const S))).map (arrowEndpoint C 1)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact SSet.mapHomotopyCategory_map_homMk (arrowEndpoint C 1)
      (e.map (overcategoryArrow (SSet.const S)))
  rw [hmap1]
  have hsrc : (arrowEndpoint C 1).app (op ⦋0⦌) ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) x) = S :=
    overcategoryArrow_app_arrowEndpoint_one S x
  have htgt : (arrowEndpoint C 1).app (op ⦋0⦌) ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) y) = S :=
    overcategoryArrow_app_arrowEndpoint_one S y
  have key : ∀ {a b : C _⦋0⦌} (ha : a = S) (hb : b = S) (d : Edge a b),
      d.edge = (Edge.id S).edge → IsIso (homMk d) := by
    rintro _ _ rfl rfl d hd
    rw [Edge.ext hd, SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact key hsrc htgt _ hconst

private theorem isIso_homMk_map_of_comp_eq {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [D.Quasicategory] {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ D} (hfg : f ≫ g = h)
    {x y : A _⦋0⦌} (e : Edge x y)
    (hf : IsIso ((SSet.mapHomotopyCategory f).map (homMk e))) :
    IsIso (homMk (e.map h)) := by
  subst hfg
  have h1 : IsIso ((SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory f).map (homMk e))) :=
    inferInstance
  have h2 : (SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory f).map (homMk e)) =
      homMk ((e.map f).map g) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact SSet.mapHomotopyCategory_map_homMk g (e.map f)
  have h3 : homMk ((e.map f).map g) = homMk (e.map (f ≫ g)) := rfl
  rw [h2, h3] at h1
  exact h1

private theorem isIso_of_isIso_overcategoryArrow
    {x y : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : Edge x y)
    (hArrIso : IsIso ((SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map (homMk e))) :
    IsIso (homMk e) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact isIso_homMk_of_isRightFibration _
    (isRightFibration_simplicialOvercategoryProjection (SSet.const S)) e
    (isIso_homMk_map_of_comp_eq (overcategoryArrow_source (SSet.const S)) e hArrIso)

/-- **Exact characterization of pullback squares under `postcompCartSquare`:**
A slice morphism `φ : f_slice ⟶ Ph'.functor g_slice` in `h(C_{/S})` maps under
`postcompCartSquare α g_slice b Ph'` to a Cartesian morphism over `arrowEndpoint C 1` (a pullback
square in `C`) if and only if `φ` is an isomorphism in `h(C_{/S})`. -/
theorem cartesianMorphisms_postcompCartSquare_iff_isIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice)) :
    letI : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
    cartesianMorphisms (arrowEndpoint C 1) (postcompCartSquare α g_slice b Ph' φ) ↔ IsIso φ := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  constructor
  · intro hcart
    have hcart' := cartesianMorphisms_overcategoryArrow_of_postcompCartSquare α g_slice b Ph' φ hcart
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    have hTargetIso := isIso_arrowEndpoint_one_overcategoryArrow e
    have hArrIso : IsIso ((SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map
        (homMk e)) :=
      (isIso_iff_cartesianMorphisms (p := arrowEndpoint C 1) _).2 ⟨hcart', hTargetIso⟩
    exact isIso_of_isIso_overcategoryArrow e hArrIso
  · exact cartesianMorphisms_postcompCartSquare_of_isIso α g_slice b Ph' φ

end QuasicategorySliceBridge

section ToposForwardHMatch

variable {X : SSet.{u + 1}} [X.Quasicategory] {S Y : X _⦋0⦌}

/-- Restatement of `cartesianMorphisms_postcompCartSquare_iff_isIso` directly in terms of
`RelativeBandFunctor.isPullbackSquareComponent` (Level 2 of Hub `#3662`). -/
theorem isPullbackSquareComponent_postcompCartSquare_iff_isIso
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice)) :
    isPullbackSquareComponent
      (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
      ((leftMappingSpaceComponentsEquiv _ _).symm (postcompCartSquare α g_slice b Ph' φ)) ↔
      IsIso φ := by
  unfold isPullbackSquareComponent
  rw [Equiv.apply_symm_apply]
  exact cartesianMorphisms_postcompCartSquare_iff_isIso α g_slice b Ph' φ

/-- **Forward `hmatch` equivalence reflection over a base `S` (slice `∞`-topos `X_{/S}`):**
If `α : 1_{X/S} ⟶ f_slice` points a trivial `(m + 1)`-gerbe over `S`, `g' = Ph'.functor g_slice`
is the pullback of a relative `(m + 1)`-gerbe over `Y`, and a slice morphism `φ : f_slice ⟶ g'`
induces the identity on the band `A_S` in `X_{/S}` (`inducedSliceEndOfBanding ... φ = 𝟙 _`), then:
1. `IsIso φ` in `(sliceAt X S).HomotopyCategory`, and
2. `postcompCartSquare α g_slice b Ph' φ` is Cartesian over `arrowEndpoint X 1` (a pullback square,
   satisfying `RelativeBandFunctor.isPullbackSquareComponent`). -/
theorem isIso_and_cartesianMorphisms_postcompCartSquare_of_inducedSliceEndOfBanding_eq_id
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (ht :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      IsFinal (sliceAt X S) (SSet.yonedaEquiv (sourcePoint ≫ α)))
    (hf :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (hg' :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      IsGerbe (m + 1) (Ph'.functor.app (op ⦋0⦌) g_slice))
    (A_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (A_comm :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := discSliceCart hX S
      letI := discSliceBraided hX S
      CommGrp (discreteObjectsCategory (sliceAt X S)))
    (U_A_iso :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := discSliceCart hX S
      letI := discSliceBraided hX S
      A_comm.X ≅ HomotopyCategory.mk A_S)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A_S.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqx : simplicialJoinInr _ _ ≫ qx =
      coprod.desc (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimx :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
      (Ph'.functor.app (op ⦋0⦌) g_slice)}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A_S.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandf :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := sliceHomotopyCart hX S
      letI := discSliceCart hX S
      letI := discSliceBraided hX S
      letI := grpObjOfDiscreteIso (isInfinityTopos_simplicialOvercategory hX S) A_S A_comm.toGrp U_A_iso
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqK hlimK hK₁ hK₂)
    (bandg' :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := sliceHomotopyCart hX S
      letI := discSliceCart hX S
      letI := discSliceBraided hX S
      letI := grpObjOfDiscreteIso (isInfinityTopos_simplicialOvercategory hX S) A_S A_comm.toGrp U_A_iso
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (Ph'.functor.app (op ⦋0⦌) g_slice) A_S hqx hlimx hx₁ hx₂)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice))
    (hφ :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := sliceHomotopyCart hX S
      letI := discSliceCart hX S
      letI := discSliceBraided hX S
      letI := grpObjOfDiscreteIso (isInfinityTopos_simplicialOvercategory hX S) A_S A_comm.toGrp U_A_iso
      inducedSliceEndOfBanding (isInfinityTopos_simplicialOvercategory hX S) A_S
        hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandf bandg' φ = 𝟙 _) :
    letI : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    IsIso φ ∧
      cartesianMorphisms (arrowEndpoint X 1) (postcompCartSquare α g_slice b Ph' φ) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := discSliceCart hX S
  let := discSliceBraided hX S
  have hIso : IsIso φ :=
    isIso_of_inducedSliceEndOfBanding_eq_id (isInfinityTopos_simplicialOvercategory hX S) m
      α (Ph'.functor.app (op ⦋0⦌) g_slice) ht hf hg' A_S A_comm U_A_iso
      hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandf bandg' φ hφ
  exact ⟨hIso, cartesianMorphisms_postcompCartSquare_of_isIso α g_slice b Ph' φ hIso⟩

/-- **Unique lift to `Gerb_n(X)` (Level 2 of Hub `#3662`) from `IsIso φ`:**
If `f_u, g_u : (unbandedGerbes X n) _⦋0⦌` have underlying arrows `targetPoint ≫ sectionArrow α` and
`overcategoryArrow Y g_slice`, then any slice isomorphism `φ : f_slice ⟶ Ph'.functor g_slice`
yields a unique component `c_u` of `leftMappingSpace f_u g_u` in `Gerb_n(X)` mapping to
`postcompCartSquare α g_slice b Ph' φ` under `unbandedGerbesIncl X n`. -/
theorem existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
    (hf_u : (unbandedGerbesIncl X n).app (op ⦋0⦌) f_u =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_u : (unbandedGerbesIncl X n).app (op ⦋0⦌) g_u =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice))
    (hφ : IsIso φ) :
    ∃! c_u : π₀ (leftMappingSpace f_u g_u),
      mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u) c_u =
        (leftMappingSpaceComponentsEquiv _ _).symm
          (eqToHom (congrArg HomotopyCategory.mk hf_u) ≫
            postcompCartSquare α g_slice b Ph' φ ≫
            eqToHom (congrArg HomotopyCategory.mk hg_u.symm)) := by
  let e := leftMappingSpaceUnbandedGerbesIso hX n f_u g_u
  let c_arr : π₀ (leftMappingSpace ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) :=
    (leftMappingSpaceComponentsEquiv _ _).symm
      (eqToHom (congrArg HomotopyCategory.mk hf_u) ≫
        postcompCartSquare α g_slice b Ph' φ ≫
        eqToHom (congrArg HomotopyCategory.mk hg_u.symm))
  have hpb : isPullbackSquareComponent
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u) c_arr := by
    let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    unfold isPullbackSquareComponent
    dsimp only [c_arr]
    rw [Equiv.apply_symm_apply, cartesianMorphisms_isIso_comp_iff,
      cartesianMorphisms_comp_iff (cartesianMorphisms_of_isIso _)]
    exact cartesianMorphisms_postcompCartSquare_of_isIso α g_slice b Ph' φ hφ
  obtain ⟨v, hv⟩ := π₀.mk_surjective c_arr
  have hv_mem : v ∈ (componentSubcomplex (isPullbackSquareComponent
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u))).obj (op ⦋0⦌) :=
    (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero _ v).2 (hv.symm ▸ hpb)
  let c_sub : π₀ (componentSubcomplex (isPullbackSquareComponent
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) : SSet.{u + 1}) := π₀.mk ⟨v, hv_mem⟩
  have hc_sub : mapπ₀ (componentSubcomplex _).ι c_sub = c_arr := by
    dsimp only [c_sub]
    rw [mapπ₀_mk]
    exact hv
  refine ⟨mapπ₀ e.inv c_sub, ?_, ?_⟩
  · dsimp only
    rw [← leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u]
    change mapπ₀ (e.hom ≫ (componentSubcomplex _).ι) (mapπ₀ e.inv c_sub) = c_arr
    rw [mapπ₀_comp_apply e.hom (componentSubcomplex _).ι, ← mapπ₀_comp_apply e.inv e.hom,
      e.inv_hom_id, mapπ₀_id_apply, hc_sub]
  · intro c' hc'
    dsimp only at hc'
    rw [← leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u] at hc'
    change mapπ₀ (e.hom ≫ (componentSubcomplex _).ι) c' = c_arr at hc'
    rw [mapπ₀_comp_apply] at hc'
    have h1 := LeanFormalizations.Quasicategories.componentSubcomplex_mapπ₀_injective _
      (hc'.trans hc_sub.symm)
    have h2 := congrArg (mapπ₀ e.inv) h1
    rw [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply] at h2
    exact h2

set_option backward.isDefEq.respectTransparency false in
/-- **Forward `hmatch` Level 3 bridge to `RelativeBandFunctor.isBandedPullbackSquareComponent`:**
Given a relative band functor `χ : Gerb_{m+1}(X) ⟶ N(B)`, a fixed target band `c₀ : B` (e.g.,
`finalBandObject hX ht A`), banded vertices `f_A, g_A` of `Gerb^A_{m+1}(X)` lying over
`targetPoint ≫ sectionArrow α` and `overcategoryArrow Y g_slice`, and a slice morphism
`φ : f_slice ⟶ Ph'.functor g_slice` satisfying `IsIso φ` (in particular, any `φ` with
`inducedSliceEndOfBanding ... φ = 𝟙 _` by
`isIso_and_cartesianMorphisms_postcompCartSquare_of_inducedSliceEndOfBanding_eq_id`):
the unique `Gerb_{m+1}(X)`-lift `c_u` of `postcompCartSquare α g_slice b Ph' φ` exists, and
`postcompCartSquare α g_slice b Ph' φ` lies in `isBandedPullbackSquareComponent` (Level 3 of Hub
`#3662`) if and only if `χ` sends `c_u` to a morphism commuting with the fixed bandings
(`eqToHom _ ≫ (functorOfMapToNerve χ).map (leftMappingSpaceComponentsEquiv _ _ c_u) ≫ eqToHom _ ≫ g_band.hom = f_band.hom`). -/
theorem isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (f_A g_A : (bandedGerbesPullback n χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice))
    (hφ : IsIso φ) :
    letI : InnerFibration (unbandedGerbesTarget X n) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
    letI : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X n)
    let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
    let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
    let f_band : Over c₀ := ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A).obj 0
    let g_band : Over c₀ := ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0
    let hfEq : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f_u) = f_band.left :=
      congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
          f_A)
    let hgEq : (functorOfMapToNerve χ).obj (HomotopyCategory.mk g_u) = g_band.left :=
      congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
          g_A)
    let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX n α g_slice b
      Ph' f_u g_u hf_A hg_A φ hφ).choose
    isBandedPullbackSquareComponent n χ (Over.forget c₀) f_A g_A
      ((leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph' φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm))) ↔
      eqToHom hfEq.symm ≫
          (functorOfMapToNerve χ).map (leftMappingSpaceComponentsEquiv f_u g_u c_u) ≫
          eqToHom hgEq ≫ g_band.hom = f_band.hom := by
  dsimp only
  let : InnerFibration (unbandedGerbesTarget X n) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
  let : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X n)
  let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
  have hspec := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX n α g_slice b
    Ph' f_u g_u hf_A hg_A φ hφ).choose_spec
  let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX n α g_slice b
    Ph' f_u g_u hf_A hg_A φ hφ).choose
  have hiff := isFixedBandComponent_over_iff hX n c₀ χ f_A g_A c_u
  dsimp only at hiff
  rw [← hiff]
  constructor
  · rintro ⟨c', hc', hfix⟩
    have heq : c' = c_u := hspec.2 c' hc'
    exact heq ▸ hfix
  · intro hfix
    exact ⟨c_u, hspec.1, hfix⟩

end ToposForwardHMatch

end ForwardHMatchBridge

end

end HigherToposTheory.BandedGerbeIdentityEquivalence
