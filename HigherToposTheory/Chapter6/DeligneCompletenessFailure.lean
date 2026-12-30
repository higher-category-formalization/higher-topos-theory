module

public import HigherToposTheory.Chapter6.EnoughPointsHypercompleteness
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.RTopSubcategory
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Points of an ∞-Topos via Final `𝒮` in `RTop` and Failure of ∞-Categorical Deligne Completeness (HTT Remark 6.5.4.7)

Complete formalization and unification of
[HTT Remark 6.5.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=703)
(April 9, 2017, printed p. 685, PDF p. 703), building on the mounted formalizations of:

* `HigherToposTheory.Chapter6.FinalInfinityTopos` (HTT Proposition 6.3.4.1: `spaces.{u}` is a
  final object of `RTop.{u}`),
* `HigherToposTheory.Chapter6.RTopSubcategory` (HTT Definition 6.3.1.5: `RTop.{u} ⊆ Cat̂_∞`),
* `HigherToposTheory.Chapter7.InfinityToposPoints` (`InfinityToposPoint`, `HasEnoughPoints`,
  Whitehead's theorem `IsNConnective.isIso_homMk_spaces`, and
  `HasEnoughPoints.hypercompletion_eq_top`),
* `HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace` (HTT Counterexample 6.5.4.5: the
  coherent space `ThreePointSpace.Sequences` with non-hypercomplete `Shv(X)`), and
* `HigherToposTheory.Chapter6.EnoughPointsHypercompleteness` (Deligne's classical completeness
  theorem for finite-cover / coherent sites with pullbacks and the compact-open site of every
  quasi-separated space, following the finite-cover sieve-separation route outlined by `Yonoha` in
  [Hub #3557 comment 8038543834](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3557#issuecomment-8038543834)).

## Main Results

1. **Points as morphisms out of the final object `𝒮` in `RTop` (HTT Prop. 6.3.4.1 + Rem. 6.5.4.7):**
   * `isFinal_spaces_RTop` / `isHFinal_spaces_RTop`: `spacesRTopVertex.{u}` is a final (and
     H-final) object of `RTop.{u}`.
   * `RTopPoint hX`: a 1-morphism `spacesRTopVertex.{u} ⟶ toposVertex hX` in `RTop.{u}`.
   * `rTopPointOfInfinityToposPoint` and `rTopPointOfInfinityToposPoint_surjective`: every
     `InfinityToposPoint X` induces an `RTopPoint`, and conversely every `RTopPoint hX` is realized
     by an `InfinityToposPoint X`.
   * `isIso_map_inverseImage_iff_of_areHomotopic` and
     `isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq`: points with homotopic pushforwards (or
     representing the same morphism in `h(RTop)`) detect the exact same equivalences in `X`.
2. **Intrinsic `RTop` characterization of `HasEnoughPoints` and equivalence invariance:**
   * `hasEnoughPoints_iff_forall_rTopPoint` / `hasEnoughPoints_iff_forall_rTopPoint_exists`:
     `HasEnoughPoints X` is equivalent to equivalence detection by `RTopPoint hX`.
   * `hasEnoughPoints_iff_of_isFinal_RTop`: using finality of `𝒮` in `RTop` (Prop. 6.3.4.1),
     `HasEnoughPoints X` is independent of the choice of final object `t` of `RTop.{u}`: testing
     along geometric morphisms `t ⟶ X` is equivalent to testing along `InfinityToposPoint X`.
   * `hasEnoughPoints_iff_of_categoricalEquivalence`: `HasEnoughPoints` is invariant under
     categorical equivalence of ∞-topoi.
   * `hasEnoughPoints_spaces`: the final ∞-topos `spaces.{u}` has enough points.
3. **Stalks of `∞`-connective morphisms, Whitehead, and hypercompleteness:**
   * `isNConnective_top_map_inverseImage`: every stalk `p^*(f)` of an `∞`-connective morphism `f`
     is `∞`-connective (hence an equivalence in `spaces.{u}` by Whitehead's theorem
     `IsNConnective.isIso_homMk_spaces`), yielding `hypercompletion_eq_top_of_hasEnoughPoints`.
4. **Failure of ∞-categorical Deligne completeness:**
   * `exists_stalkwiseIso_not_isIso_sheavesOfSpace_sequences`: on the coherent space
     `X = ULift.{u + 1} ThreePointSpace.Sequences.{u}` from Counterexample 6.5.4.5, there exists
     an `∞`-connective morphism in `Shv(X)` whose stalk at every point is an equivalence yet which
     is not an equivalence in `Shv(X)`.
   * `coherentSpace_sheafTopos_not_always_hasEnoughPoints` and `remark_6_5_4_7`: packages all
     printed clauses of HTT Remark 6.5.4.7.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory.EnoughPointsHypercompleteness
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.DeligneCompletenessFailure

noncomputable section

/-! ### Section 1: Finality of `𝒮` in `RTop` and Points as `RTop` Morphisms -/

/-- **HTT Proposition 6.3.4.1 / Remark 6.5.4.7.** The ∞-category of spaces `spaces.{u}` is a
final object of `RTop.{u}`. -/
theorem isFinal_spaces_RTop :
    IsFinal (RTop.{u} : SSet.{u + 2}) spacesRTopVertex.{u} :=
  isFinal_spaces_rTop.{u}

/-- The ∞-category of spaces `spaces.{u}` is an H-final object of `RTop.{u}`. -/
theorem isHFinal_spaces_RTop :
    SimplicialMap.IsHFinal spacesRTopVertex.{u} :=
  isHFinal_spaces_rTop.{u}

/-- A point of an ∞-topos `X` viewed directly as a 1-morphism `𝒮 ⟶ X` (an edge from
`spacesRTopVertex.{u}` to `toposVertex hX`) in `RTop.{u}`. -/
abbrev RTopPoint {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    Type (u + 2) :=
  Edge spacesRTopVertex.{u} (toposVertex hX)

/-- The `RTop.{u}` 1-morphism `𝒮 ⟶ X` associated to a point `p : InfinityToposPoint X`. -/
@[expose] def rTopPointOfInfinityToposPoint {X : SSet.{u + 1}} (p : InfinityToposPoint X) :
    RTopPoint p.targetTopos := by
  let e : (RTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv (geometricMorphismEdge p)
  have hval : e.1 = SSet.yonedaEquiv
      ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val := by
    change SSet.yonedaEquiv (geometricMorphismEdge p ≫ RTop.{u}.ι) = _
    rw [geometricMorphismEdge_ι]
  have hsrc : (RTop.{u} : SSet.{u + 2}).δ 1 e = spacesRTopVertex.{u} := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ 1 e.1 = (spacesRTopVertex.{u}).1
    rw [hval]
    apply catInfinity.vertexEquiv.{u + 1}.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact (((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
      (toSmallQuasicategory p.targetTopos)).symm p.pushforward).property.1).trans
      (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  have htgt : (RTop.{u} : SSet.{u + 2}).δ 0 e = toposVertex p.targetTopos := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ 0 e.1 = (toposVertex p.targetTopos).1
    rw [hval]
    apply catInfinity.vertexEquiv.{u + 1}.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact (((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
      (toSmallQuasicategory p.targetTopos)).symm p.pushforward).property.2).trans
      (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  exact Edge.mk e hsrc htgt

@[simp]
theorem rTopPointOfInfinityToposPoint_edge_val {X : SSet.{u + 1}} (p : InfinityToposPoint X) :
    (rTopPointOfInfinityToposPoint p).edge.1 =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1}
        (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val := by
  change SSet.yonedaEquiv (geometricMorphismEdge p ≫ RTop.{u}.ι) = _
  rw [geometricMorphismEdge_ι]

private theorem isRTopMorphism_of_eqToHom {A A' B B' : SSet.{u + 1}}
    (hA : A' = A) (hB : B = B') {f : A ⟶ B} (hf : IsRTopMorphism.{u} f) :
    IsRTopMorphism.{u} (eqToHom hA ≫ f ≫ eqToHom hB) := by
  cases hA; cases hB
  simpa using hf

/-- Every 1-morphism `e : spacesRTopVertex ⟶ toposVertex hX` in `RTop.{u}` is realized as
`rTopPointOfInfinityToposPoint p` for an `InfinityToposPoint X`. -/
theorem rTopPointOfInfinityToposPoint_surjective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (e : RTopPoint hX) :
    ∃ p : InfinityToposPoint X, rTopPointOfInfinityToposPoint p = e := by
  have hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.edge.1) =
      toSmallQuasicategory isInfinityTopos_spaces.{u} := by
    have h1 : (largeCatInfinity.{u}).δ 1 e.edge.1 = (spacesRTopVertex.{u}).1 :=
      congrArg Subtype.val e.src_eq
    rw [h1]
    exact Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _
  have htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.edge.1) =
      toSmallQuasicategory hX := by
    have h0 : (largeCatInfinity.{u}).δ 0 e.edge.1 = (toposVertex hX).1 :=
      congrArg Subtype.val e.tgt_eq
    rw [h0]
    exact Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _
  have heRTop : IsRTopMorphism.{u} (edgeFunctor e.edge.1) :=
    ((mem_RTop_edge_iff e.edge.1).1 e.edge.2).2.2
  let f : spaces.{u} ⟶ X :=
    eqToHom (congrArg Subtype.val hsrc).symm ≫ edgeFunctor e.edge.1 ≫
      eqToHom (congrArg Subtype.val htgt)
  have hfRTop : IsRTopMorphism.{u} f :=
    isRTopMorphism_of_eqToHom (congrArg Subtype.val hsrc).symm (congrArg Subtype.val htgt) heRTop
  obtain ⟨p, hp⟩ := (isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_spaces.{u} hX f).1
    hfRTop
  refine ⟨p, ?_⟩
  cases e with
  | mk s hs ht =>
    dsimp only [rTopPointOfInfinityToposPoint]
    congr 1
    apply Subtype.ext
    change SSet.yonedaEquiv (geometricMorphismEdge p ≫ RTop.{u}.ι) = s.1
    rw [geometricMorphismEdge_ι, hp]
    let ce : CoherentNerveEdge
        (show catInfinitySimplicial.{u + 1} from toSmallQuasicategory isInfinityTopos_spaces.{u})
        (toSmallQuasicategory hX) :=
      ⟨SSet.yonedaEquiv.symm s.1,
       by
         change catInfinity.vertexEquiv.{u + 1}
             (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm s.1)) = _
         rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
         exact hsrc,
       by
         change catInfinity.vertexEquiv.{u + 1}
             (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm s.1)) = _
         rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
         exact htgt⟩
    have hce : catInfinity.edgeEquiv.{u + 1}
        (toSmallQuasicategory isInfinityTopos_spaces.{u}) (toSmallQuasicategory hX) ce = f := by
      have hgen : ∀ (A B C D : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
          (e₁ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
          (e₂ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D),
          e₁.val = e₂.val →
          catInfinity.edgeEquiv.{u + 1} C D e₂ =
            eqToHom (congrArg Subtype.val hA).symm ≫
              catInfinity.edgeEquiv.{u + 1} A B e₁ ≫ eqToHom (congrArg Subtype.val hB) := by
        rintro A B _ _ rfl rfl e₁ e₂ h
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg _ (Subtype.ext h.symm)
      exact hgen _ _ _ _ hsrc htgt (coherentEdgeOfSimplex s.1) ce rfl
    have hsymm : (catInfinity.edgeEquiv.{u + 1}
        (toSmallQuasicategory isInfinityTopos_spaces.{u}) (toSmallQuasicategory hX)).symm f = ce :=
      (catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_eq.2 hce.symm
    rw [hsymm]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv s.1

/-- Two functors that are homotopic preserve and reflect equivalences identically. -/
private theorem isIso_homMk_map_iff_of_areHomotopic {Y Z : SSet.{u + 1}} [Z.Quasicategory]
    {f g : Y ⟶ Z} (h : AreHomotopic f g) {a b : Y _⦋0⦌} (e : Edge a b) :
    IsIso (homMk (e.map f)) ↔ IsIso (homMk (e.map g)) := by
  obtain ⟨α⟩ := h.nonempty_mapHomotopyCategory_iso
  have hnat := α.hom.naturality (homMk e)
  have hiff : IsIso ((mapHomotopyCategory f).map (homMk e)) ↔
      IsIso ((mapHomotopyCategory g).map (homMk e)) := by
    constructor
    · intro _
      have : IsIso (α.hom.app (HomotopyCategory.mk a) ≫ (mapHomotopyCategory g).map (homMk e)) :=
        hnat ▸ inferInstance
      exact IsIso.of_isIso_comp_left (α.hom.app (HomotopyCategory.mk a)) _
    · intro _
      have : IsIso ((mapHomotopyCategory f).map (homMk e) ≫ α.hom.app (HomotopyCategory.mk b)) :=
        hnat.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (α.hom.app (HomotopyCategory.mk b))
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hiff
  exact hiff

/-- Points of an ∞-topos `X` with homotopic direct images have homotopic stalks and therefore
detect the exact same equivalences in `X`. -/
theorem isIso_map_inverseImage_iff_of_areHomotopic {X : SSet.{u + 1}}
    {p q : InfinityToposPoint X} (h : AreHomotopic p.pushforward q.pushforward)
    {x y : X _⦋0⦌} (f : Edge x y) :
    IsIso (homMk (f.map p.inverseImage)) ↔ IsIso (homMk (f.map q.inverseImage)) :=
  isIso_homMk_map_iff_of_areHomotopic ((p.areHomotopic_pushforward_iff_inverseImage q).1 h) f

/-- Points of an ∞-topos `X` representing the same morphism `𝒮 ⟶ X` in `h(RTop)` have homotopic
direct images and therefore detect the exact same equivalences in `X`. -/
theorem isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq {X : SSet.{u + 1}}
    {p q : InfinityToposPoint X}
    (h : homMk (rTopPointOfInfinityToposPoint p) = homMk (rTopPointOfInfinityToposPoint q))
    {x y : X _⦋0⦌} (f : Edge x y) :
    IsIso (homMk (f.map p.inverseImage)) ↔ IsIso (homMk (f.map q.inverseImage)) := by
  have hcat : homMk ((rTopPointOfInfinityToposPoint p).map RTop.{u}.ι) =
      homMk ((rTopPointOfInfinityToposPoint q).map RTop.{u}.ι) := by
    have hmap := congrArg (mapHomotopyCategory RTop.{u}.ι).map h
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hmap
    exact hmap
  let S := toSmallQuasicategory isInfinityTopos_spaces.{u}
  let T := toSmallQuasicategory p.targetTopos
  let e₁ := (catInfinity.edgeEquiv.{u + 1} S T).symm p.pushforward
  let e₂ := (catInfinity.edgeEquiv.{u + 1} S T).symm q.pushforward
  have hEdgeEq : ∀ {a b : (largeCatInfinity.{u}) _⦋0⦌} (e₁' e₂' : Edge a b),
      e₁'.edge = e₂'.edge → homMk e₁' = homMk e₂' := by
    intro a b e₁' e₂' h'
    cases e₁'; cases e₂'
    cases h'
    rfl
  have h1 : homMk ((rTopPointOfInfinityToposPoint p).map RTop.{u}.ι) =
      homMk (show Edge (catInfinity.vertexEquiv.symm S) (catInfinity.vertexEquiv.symm T) from
        Edge.mk (SSet.yonedaEquiv e₁.val)
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]; exact e₁.property.1))
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]; exact e₁.property.2))) :=
    hEdgeEq _ _ (rTopPointOfInfinityToposPoint_edge_val p)
  have h2 : homMk ((rTopPointOfInfinityToposPoint q).map RTop.{u}.ι) =
      homMk (show Edge (catInfinity.vertexEquiv.symm S) (catInfinity.vertexEquiv.symm T) from
        Edge.mk (SSet.yonedaEquiv e₂.val)
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]; exact e₂.property.1))
          (catInfinity.vertexEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]; exact e₂.property.2))) :=
    hEdgeEq _ _ (rTopPointOfInfinityToposPoint_edge_val q)
  have hHom := areHomotopic_of_catInfinity_homMk_eq (e₁ := e₁) (e₂ := e₂)
    (h1.symm.trans (hcat.trans h2))
  have hHom' : AreHomotopic p.pushforward q.pushforward := by
    have hp : catInfinity.edgeEquiv.{u + 1} S T e₁ = p.pushforward :=
      (catInfinity.edgeEquiv.{u + 1} S T).apply_symm_apply p.pushforward
    have hq : catInfinity.edgeEquiv.{u + 1} S T e₂ = q.pushforward :=
      (catInfinity.edgeEquiv.{u + 1} S T).apply_symm_apply q.pushforward
    exact hp ▸ hq ▸ hHom
  exact isIso_map_inverseImage_iff_of_areHomotopic hHom' f

/-! ### Section 2: Intrinsic `RTop` Characterization of `HasEnoughPoints` and Invariance -/

/-- `HasEnoughPoints X` is equivalently tested on all 1-morphisms `𝒮 ⟶ X` in `RTop.{u}` (with
any choice of realizing `InfinityToposPoint X`). -/
theorem hasEnoughPoints_iff_forall_rTopPoint {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasEnoughPoints X ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
        (∀ e : RTopPoint hX, ∀ p : InfinityToposPoint X,
          rTopPointOfInfinityToposPoint p = e → IsIso (homMk (f.map p.inverseImage))) →
        IsIso (homMk f) := by
  constructor
  · intro hpts x y f hf
    exact hpts f fun p ↦ hf (rTopPointOfInfinityToposPoint p) p rfl
  · intro h x y f hf
    exact h f fun _ p _ ↦ hf p

/-- Equivalent existential form: a morphism `f` in `X` has invertible stalks at all points iff
every `e : RTopPoint hX` is realized by some point `p` inverting `f`. -/
theorem hasEnoughPoints_iff_forall_rTopPoint_exists {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasEnoughPoints X ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
        (∀ e : RTopPoint hX, ∃ p : InfinityToposPoint X,
          rTopPointOfInfinityToposPoint p = e ∧ IsIso (homMk (f.map p.inverseImage))) →
        IsIso (homMk f) := by
  constructor
  · intro hpts x y f hf
    refine hpts f fun p ↦ ?_
    obtain ⟨q, hqp, hq⟩ := hf (rTopPointOfInfinityToposPoint p)
    exact (isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq (congrArg homMk hqp.symm) f).2 hq
  · intro h x y f hf
    refine h f fun e ↦ ?_
    obtain ⟨p, rfl⟩ := rTopPointOfInfinityToposPoint_surjective hX e
    exact ⟨p, rfl, hf p⟩

private theorem isIso_homMk_map_iff_of_categoricalEquivalence
    {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : SSet.categoricalEquivalences e)
    {x y : A _⦋0⦌} (f : Edge x y) :
    IsIso (homMk (f.map e)) ↔ IsIso (homMk f) := by
  have : (mapHomotopyCategory e).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2
      he).isEquivalence_mapHomotopyCategory
  constructor
  · intro h
    have h' : IsIso ((mapHomotopyCategory e).map (homMk f)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact h
    exact isIso_of_reflects_iso (homMk f) (mapHomotopyCategory e)
  · intro h
    have h' : IsIso ((mapHomotopyCategory e).map (homMk f)) := inferInstance
    rw [SSet.mapHomotopyCategory_map_homMk] at h'
    exact h'

private theorem isIso_homMk_map_comp_iff_of_categoricalEquivalence
    {A B C : SSet.{u + 1}} [B.Quasicategory] [C.Quasicategory]
    (g : A ⟶ B) {e : B ⟶ C} (he : SSet.categoricalEquivalences e)
    {x y : A _⦋0⦌} (f : Edge x y) :
    IsIso (homMk (f.map (g ≫ e))) ↔ IsIso (homMk (f.map g)) := by
  have heq : (f.map (g ≫ e)).edge = ((f.map g).map e).edge := by
    simp [Edge.map]
  have hiso_eq : IsIso (homMk (f.map (g ≫ e))) ↔ IsIso (homMk ((f.map g).map e)) :=
    ⟨isIso_homMk_of_edge_eq _ _ heq, isIso_homMk_of_edge_eq _ _ heq.symm⟩
  exact hiso_eq.trans (isIso_homMk_map_iff_of_categoricalEquivalence he (f.map g))

/-- **Intrinsic `RTop` finality characterization (HTT Prop. 6.3.4.1 + Remark 6.5.4.7).**
For any final object `t` of `RTop.{u}` (with underlying ∞-topos `T = vertexCarrier t.val`), an
∞-topos `X` has enough points if and only if equivalences in `X` are detected by the inverse images
of all geometric morphisms `T ⟶ X`. In particular, the definition of `HasEnoughPoints` is
independent of the choice of final object `𝒮` of `RTop.{u}`. -/
theorem hasEnoughPoints_iff_of_isFinal_RTop {X : SSet.{u + 1}}
    {t : (RTop.{u} : SSet.{u + 2}) _⦋0⦌} (ht : IsFinal (RTop.{u} : SSet.{u + 2}) t) :
    HasEnoughPoints X ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
        (∀ p : GeometricMorphism.{u, u + 1} (vertexCarrier t.val) X,
          IsIso (homMk (f.map p.inverseImage))) →
        IsIso (homMk f) := by
  have hT : IsInfinityTopos.{u, u + 1} (vertexCarrier t.val) :=
    (mem_RTop_vertex_iff t.val).1 t.property
  have : (vertexCarrier t.val).Quasicategory := quasicategory_of_isInfinityTopos hT
  have : (RTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_RTop.{u}
  obtain ⟨iso⟩ := ToposShape.nonempty_iso_of_isFinal ht isFinal_spaces_RTop.{u}
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have heIso : IsIso (homMk (Edge.mk' e.edge)) := by
    have hAux : ∀ {a b : (RTop.{u} : SSet.{u + 2}) _⦋0⦌} (e' : Edge a b),
        IsIso (homMk e') → IsIso (homMk (Edge.mk' e'.edge)) := by
      rintro a b ⟨s, rfl, rfl⟩ h
      exact h
    exact hAux e (he ▸ iso.isIso_hom)
  have hCat : SSet.categoricalEquivalences (edgeFunctor e.edge.1) :=
    (isIso_homMk_rTop_iff e.edge).1 heIso
  have hsrc : vertexCarrier ((largeCatInfinity.{u}).δ 1 e.edge.1) = vertexCarrier t.val :=
    congrArg vertexCarrier (congrArg Subtype.val e.src_eq)
  have htgt : vertexCarrier ((largeCatInfinity.{u}).δ 0 e.edge.1) = spaces.{u} := by
    have h0 : (largeCatInfinity.{u}).δ 0 e.edge.1 = (spacesRTopVertex.{u}).1 :=
      congrArg Subtype.val e.tgt_eq
    rw [h0]
    exact congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _)
  let uMap : vertexCarrier t.val ⟶ spaces.{u} :=
    eqToHom hsrc.symm ≫ edgeFunctor e.edge.1 ≫ eqToHom htgt
  have huCat : SSet.categoricalEquivalences uMap :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hCat (SSet.categoricalEquivalences.of_isIso _))
  obtain ⟨φ, hφ_eq, hφ_left, hφ_right⟩ :=
    exists_geometricMorphism_of_equivalence hT isInfinityTopos_spaces.{u} huCat
  have hφ_inv_cat : SSet.categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
      ⟨φ.pushforward,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_right),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_left)⟩
  obtain ⟨ψ, hψ_eq, hψ_left, hψ_right⟩ :=
    exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u} hT hφ_inv_cat
  have hψ_inv_cat : SSet.categoricalEquivalences ψ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse ψ.inverseImage).2
      ⟨ψ.pushforward,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hψ_eq ▸ hψ_right),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hψ_eq ▸ hψ_left)⟩
  constructor
  · intro hpts x y f hf
    refine hpts f fun p ↦ ?_
    have hcomp : IsIso (homMk (f.map (p.inverseImage ≫ φ.inverseImage))) := hf (φ.comp p)
    exact (isIso_homMk_map_comp_iff_of_categoricalEquivalence p.inverseImage hφ_inv_cat f).1 hcomp
  · intro hpts x y f hf
    refine hpts f fun q ↦ ?_
    have hcomp : IsIso (homMk (f.map (q.inverseImage ≫ ψ.inverseImage))) := hf (ψ.comp q)
    exact (isIso_homMk_map_comp_iff_of_categoricalEquivalence q.inverseImage hψ_inv_cat f).1 hcomp

/-- `HasEnoughPoints` is invariant under categorical equivalence of ∞-topoi. -/
theorem hasEnoughPoints_iff_of_categoricalEquivalence {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) :
    HasEnoughPoints X ↔ HasEnoughPoints Y := by
  have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
  have : Y.Quasicategory := quasicategory_of_isInfinityTopos hY
  have key : ∀ {A B : SSet.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A)
      (hB : IsInfinityTopos.{u, u + 1} B) {g : A ⟶ B},
      SSet.categoricalEquivalences g → HasEnoughPoints B → HasEnoughPoints A := by
    intro A B hA hB g hg hBpts x y f hf
    have : A.Quasicategory := quasicategory_of_isInfinityTopos hA
    have : B.Quasicategory := quasicategory_of_isInfinityTopos hB
    obtain ⟨φ, hφ_eq, hφ_left, hφ_right⟩ := exists_geometricMorphism_of_equivalence hA hB hg
    have hφ_inv_cat : SSet.categoricalEquivalences φ.inverseImage :=
      (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
        ⟨φ.pushforward,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_right),
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_left)⟩
    obtain ⟨ψ, hψ_eq, hψ_left, hψ_right⟩ :=
      exists_geometricMorphism_of_equivalence hB hA hφ_inv_cat
    have hψ_inv_hom : AreHomotopic ψ.inverseImage g := by
      have h1 : AreHomotopic (ψ.inverseImage ≫ (φ.inverseImage ≫ g)) (ψ.inverseImage ≫ 𝟙 B) :=
        hφ_right.comp_left ψ.inverseImage
      have h2 : AreHomotopic ((ψ.inverseImage ≫ φ.inverseImage) ≫ g) (𝟙 A ≫ g) :=
        hψ_right.comp_right g
      rw [Category.comp_id] at h1
      rw [Category.id_comp, Category.assoc] at h2
      exact h1.symm.trans h2
    have hfg : IsIso (homMk (f.map g)) := by
      refine hBpts (f.map g) fun p ↦ ?_
      have hp : IsIso (homMk (f.map (ψ.inverseImage ≫ p.inverseImage))) := hf (p.comp ψ)
      have hhom : AreHomotopic (ψ.inverseImage ≫ p.inverseImage) (g ≫ p.inverseImage) :=
        hψ_inv_hom.comp_right p.inverseImage
      have hgp : IsIso (homMk (f.map (g ≫ p.inverseImage))) :=
        (isIso_homMk_map_iff_of_areHomotopic hhom f).1 hp
      have heq : (f.map (g ≫ p.inverseImage)).edge = ((f.map g).map p.inverseImage).edge := by
        simp [Edge.map]
      exact isIso_homMk_of_edge_eq _ _ heq hgp
    exact (isIso_homMk_map_iff_of_categoricalEquivalence hg f).1 hfg
  obtain ⟨φ, hφ_eq, hφ_left, hφ_right⟩ := exists_geometricMorphism_of_equivalence hX hY he
  have hφ_inv_cat : SSet.categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
      ⟨φ.pushforward,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_right),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hφ_eq ▸ hφ_left)⟩
  exact ⟨key hY hX hφ_inv_cat, key hX hY he⟩

/-- The final ∞-topos `spaces.{u}` has enough points (witnessed by the identity geometric
morphism `id : 𝒮 ⟶ 𝒮`). -/
theorem hasEnoughPoints_spaces : HasEnoughPoints spaces.{u} := by
  intro x y f hf
  have hid : IsIso (homMk (f.map (identityGeometricMorphism isInfinityTopos_spaces.{u}).inverseImage)) :=
    hf (identityGeometricMorphism isInfinityTopos_spaces.{u})
  have heq : (f.map (𝟙 spaces.{u})).edge = f.edge := by
    simp [Edge.map]
  exact isIso_homMk_of_edge_eq _ _ heq hid

/-! ### Section 3: Stalks of `∞`-Connective Morphisms, Whitehead, and Hypercompleteness -/

/-- **HTT Remark 6.5.4.7 (stalks of `∞`-connective morphisms).** If `f` is an `∞`-connective
morphism in an ∞-topos `X`, then for every point `p` of `X`, the stalk `p^*(f)` is `∞`-connective
in `spaces.{u}` (and hence an equivalence by Whitehead's theorem
`IsNConnective.isIso_homMk_spaces`). -/
theorem isNConnective_top_map_inverseImage {X : SSet.{u + 1}} {x y : X _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective ⊤ f) (p : InfinityToposPoint X) :
    IsNConnective ⊤ (f.map p.inverseImage) :=
  isNConnective_top_of_isIso (hf.isIso_map_inverseImage p)

/-- **HTT Remark 6.5.4.7 (enough points ⇒ hypercomplete).** Every ∞-topos `X` with enough points
is hypercomplete (`hypercompletion X = ⊤`). -/
theorem hypercompletion_eq_top_of_hasEnoughPoints {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hpts : HasEnoughPoints X) :
    hypercompletion X = ⊤ :=
  letI : X.Quasicategory := quasicategory_of_isInfinityTopos hX
  hpts.hypercompletion_eq_top

/-! ### Section 4: Failure of ∞-Categorical Deligne Completeness (HTT Remark 6.5.4.7) -/

/-- On the coherent space `X = ULift.{u + 1} ThreePointSpace.Sequences.{u}` from HTT Counterexample
6.5.4.5, there exists an `∞`-connective morphism `f` in `Shv(X)` whose stalk `p^*(f)` is an
equivalence in `spaces.{u}` for every point `p` of `Shv(X)`, yet `f` is not an equivalence in
`Shv(X)`. -/
theorem exists_stalkwiseIso_not_isIso_sheavesOfSpace_sequences :
    let X : Type (u + 1) := ULift.{u + 1} ThreePointSpace.Sequences.{u}
    ∃ (F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (f : Edge F G),
      IsNConnective ⊤ f ∧
      (∀ p : InfinityToposPoint (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
        IsIso (homMk (f.map p.inverseImage))) ∧
      ¬ IsIso (homMk f) := by
  intro X
  have hne : hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
    hypercompletion_sheavesOfSpace_sequences_ne_top.{u}
  by_contra hall
  push Not at hall
  apply hne
  rw [hypercompletion_eq_top_iff]
  intro e he
  let f : Edge ((sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv e))
      ((sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv e)) :=
    Edge.mk' (SSet.yonedaEquiv e)
  exact hall _ _ f he (fun p ↦ he.isIso_map_inverseImage p)

/-- There exists a coherent topological space `X` (`CompactSpace`, `QuasiSeparatedSpace`,
`PrespectralSpace`) whose ∞-topos of space-valued sheaves `Shv(X)` is not hypercomplete and does
not have enough points. -/
theorem coherentSpace_sheafTopos_not_always_hasEnoughPoints :
    ∃ (X : Type (u + 1)) (_ : TopologicalSpace X) (_ : Small.{u} X),
      CompactSpace X ∧ QuasiSeparatedSpace X ∧ PrespectralSpace X ∧
      IsInfinityTopos.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ∧
      hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≠ ⊤ ∧
      ¬ HasEnoughPoints (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  letI : QuasiSeparatedSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    quasiSeparatedSpace_ulift
  letI : PrespectralSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    prespectralSpace_ulift
  ⟨ULift.{u + 1} ThreePointSpace.Sequences.{u}, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    isInfinityTopos_sheavesOfSpace _,
    hypercompletion_sheavesOfSpace_sequences_ne_top.{u},
    not_hasEnoughPoints_sheavesOfSpace_sequences.{u}⟩

/-- **HTT Remark 6.5.4.7.** Unified statement of all clauses of Remark 6.5.4.7:
1. `spaces.{u}` is an ∞-topos and a final object of `RTop.{u}` (Proposition 6.3.4.1).
2. Points of an ∞-topos `X` correspond to 1-morphisms `𝒮 ⟶ X` in `RTop.{u}`, and
   `HasEnoughPoints X` is equivalently characterized using any final object `t` of `RTop.{u}`.
3. For every `∞`-connective morphism `f` in an ∞-topos `X` and every point `p` of `X`, the stalk
   `p^*(f)` is `∞`-connective and hence an equivalence in `spaces.{u}` by Whitehead's theorem.
4. Consequently, every ∞-topos with enough points is hypercomplete (`hypercompletion X = ⊤`).
5. Whereas Deligne's completeness theorem holds classically for coherent / finite-cover sites with
   pullbacks (and in particular for the compact-open and open-set sites of the coherent space
   `X = ULift.{u + 1} ThreePointSpace.Sequences.{u}` from Counterexample 6.5.4.5), the ∞-topos
   `Shv(X)` is non-hypercomplete, does not have enough points, and admits an `∞`-connective
   non-equivalence whose stalk at every point is an equivalence — showing that Deligne's theorem
   fails in the ∞-categorical context. -/
theorem remark_6_5_4_7 :
    let X : Type (u + 1) := ULift.{u + 1} ThreePointSpace.Sequences.{u}
    -- (1) 𝒮 is an ∞-topos and a final object of RTop (HTT Prop. 6.3.4.1)
    IsInfinityTopos.{u, u + 1} spaces.{u} ∧
    IsFinal (RTop.{u} : SSet.{u + 2}) spacesRTopVertex.{u} ∧
    -- (2) Enough points is intrinsic to any final object of RTop
    (∀ (Y : SSet.{u + 1}) (t : (RTop.{u} : SSet.{u + 2}) _⦋0⦌),
      IsFinal (RTop.{u} : SSet.{u + 2}) t →
      (HasEnoughPoints Y ↔
        ∀ ⦃a b : Y _⦋0⦌⦄ (f : Edge a b),
          (∀ p : GeometricMorphism.{u, u + 1} (vertexCarrier t.val) Y,
            IsIso (homMk (f.map p.inverseImage))) →
          IsIso (homMk f))) ∧
    -- (3) Stalks of ∞-connective morphisms are ∞-connective, hence equivalences by Whitehead
    (∀ (Y : SSet.{u + 1}) ⦃a b : Y _⦋0⦌⦄ (f : Edge a b),
      IsNConnective ⊤ f →
      ∀ p : InfinityToposPoint Y,
        IsNConnective ⊤ (f.map p.inverseImage) ∧ IsIso (homMk (f.map p.inverseImage))) ∧
    -- (4) Enough points implies hypercomplete
    (∀ (Y : SSet.{u + 1}), IsInfinityTopos.{u, u + 1} Y →
      HasEnoughPoints Y → hypercompletion Y = ⊤) ∧
    -- (5) Classical vs ∞-categorical Deligne completeness failure on coherent X
    CompactSpace X ∧ QuasiSeparatedSpace X ∧ PrespectralSpace X ∧
    (letI : QuasiSeparatedSpace X := quasiSeparatedSpace_ulift;
      GrothendieckTopology.HasEnoughPoints.{u + 1} (compactOpenTopology X)) ∧
    GrothendieckTopology.HasEnoughPoints.{u + 1} (Opens.grothendieckTopology X) ∧
    IsInfinityTopos.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ∧
    hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≠ ⊤ ∧
    ¬ HasEnoughPoints (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ∧
    (∃ (F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (f : Edge F G),
      IsNConnective ⊤ f ∧
      (∀ p : InfinityToposPoint (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
        IsIso (homMk (f.map p.inverseImage))) ∧
      ¬ IsIso (homMk f)) := by
  let _ : QuasiSeparatedSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    quasiSeparatedSpace_ulift
  let _ : PrespectralSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
    prespectralSpace_ulift
  exact
    ⟨isInfinityTopos_spaces.{u},
     isFinal_spaces_RTop.{u},
     fun _ _ ht ↦ hasEnoughPoints_iff_of_isFinal_RTop ht,
     fun _ _ _ _ hf p ↦ ⟨isNConnective_top_map_inverseImage hf p, hf.isIso_map_inverseImage p⟩,
     fun _ hY hpts ↦ hypercompletion_eq_top_of_hasEnoughPoints hY hpts,
     inferInstance,
     inferInstance,
     inferInstance,
     hasEnoughPoints_compactOpenTopology _,
     inferInstance,
     isInfinityTopos_sheavesOfSpace _,
     hypercompletion_sheavesOfSpace_sequences_ne_top.{u},
     not_hasEnoughPoints_sheavesOfSpace_sequences.{u},
     exists_stalkwiseIso_not_isIso_sheavesOfSpace_sequences.{u}⟩

end

end HigherToposTheory.DeligneCompletenessFailure
