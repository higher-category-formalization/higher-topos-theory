module

public import HigherToposTheory.Chapter6.RealizationConnectivityLocalization
public import HigherToposTheory.Chapter6.NativeRealizationArrow
import all HigherToposTheory.Chapter6.RealizationLocalization
import all HigherToposTheory.Chapter6.SpacesSliceChart
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# From strict cocones to the original augmentation

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680. The strict model need only agree up to equivalence on
**unaugmented** transformations. Extend that equivalence over the given
cone, and compare the resulting two actual prisms over a common base.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalClosed MonoidalCategory CartesianMonoidalCategory
open SSet Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.RealizationLocalization

open RealizationConnectivity

set_option backward.isDefEq.respectTransparency false in
/-- Every native edge is induced by an actual map between the specified
Kan complexes. This is equality of edges, not just agreement in `h𝒮`. -/
theorem exists_spacesEdge (X Y : KanCat.{u}) (e : Δ[1] ⟶ spaces.{u})
    (h₀ : stdSimplex.δ 1 ≫ e = SSet.const (spaces.ofKan X))
    (h₁ : stdSimplex.δ 0 ≫ e = SSet.const (spaces.ofKan Y)) :
    ∃ f : X.obj ⟶ Y.obj,
      SSet.yonedaEquiv.symm (@spacesEdge _ _ X.property Y.property f).edge = e := by
  let D := simplicialEnrichmentULift.{u,u+1} KanCat.{u}
  let i := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
  have endpoint (j : Fin 2) (Z : KanCat.{u}) (h : stdSimplex.δ j ≫ e = SSet.const (spaces.ofKan Z)) :
      coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ j ≫ e ≫ i.inv)) = Z := by
    apply (Equiv.eq_symm_apply _).1
    apply (i.app (op ⦋0⦌)).toEquiv.injective
    change (i.hom.app _) _ = (i.hom.app _) _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, h, SSet.yonedaEquiv_const]
    exact (simplicialNerveEnrichmentULiftIso_ofObjects KanCat Z).symm
  let a : CoherentNerveEdge (C := D) X Y := ⟨e ≫ i.inv, endpoint 1 X h₀, endpoint 0 Y h₁⟩
  let b := (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv (C := D) X Y a)
  let g : X ⟶ Y := (eHomEquiv SSet.{u}).symm
    ((SplitUniverseQuillen.liftPointEquiv.{u,u+1} _).symm b)
  refine ⟨g.hom, ?_⟩
  rw [spacesEdge_eq_coherentNerveEdgeOfPoint, coherentNerveEdgeOfPoint_eq]
  change ((coherentNerveEdgeEquiv (C := D) X Y).symm (SSet.unitHomEquiv _
    (SplitUniverseQuillen.liftPointEquiv.{u,u+1} _ (eHomEquiv SSet.{u} g)))).val ≫ i.hom = e
  dsimp only [g]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only [b]
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  change (e ≫ i.inv) ≫ i.hom = e
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem extend_base {A B X : SSet.{u}} [X.Quasicategory] (j : A ⟶ B) [Mono j]
    (p : B ⟶ X) {d : A ⟶ X} (h : AreHomotopic (j ≫ p) d) :
    ∃ q : B ⟶ X, j ≫ q = d ∧ AreHomotopic p q := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨G, g₀, g⟩ := exists_coherentCylinder_extension_of_mono j p H h₀
  refine ⟨lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ G, ?_,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder G g₀ rfl)⟩
  rw [← h₁, ← g, lift_whiskerRight_assoc, ← Category.assoc, comp_lift, Category.id_comp,
    Category.comp_id, SSet.comp_const]

private theorem component_homotopic {A X : SSet.{u}} [X.Quasicategory]
    {p q : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X} (h : AreHomotopic p q) (t : Δ[0] ⟶ A) :
    AreHomotopic (component p t) (component q t) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨i⟩ := h
  let F := SSet.mapHomotopyCategory (evalAtVertex (SSet.yonedaEquiv t) ((ihom Δ[1]).obj X))
  have a := F.mapIso i
  let E := evalAtVertex (SSet.yonedaEquiv t) ((ihom Δ[1]).obj X)
  change HomotopyCategory.mk (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ p)) ≅
    HomotopyCategory.mk (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ q)) at a
  unfold E at a
  rw [eval_functionSpaceVertex, eval_functionSpaceVertex] at a
  rw [component, component, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  exact ⟨a⟩

variable {K : SSet.{u+1}}

/-- Write an arrow diagram as a prism with the interval on the right. -/
abbrev prism (p : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :=
  (β_ K (Δ[1] : SSet.{u+1})).hom ≫ uncurry p

private theorem prism_restrict {J : SSet.{u+1}} (t : J ⟶ K)
    (p : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :
    (t ▷ Δ[1]) ≫ prism p = prism (t ≫ p) := by
  rw [prism, prism, BraidedCategory.braiding_naturality_left_assoc, uncurry_natural_left]

private theorem prism_component (t : Δ[0] ⟶ K)
    (p : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :
    (t ▷ Δ[1]) ≫ prism p = snd _ _ ≫ component p t := by
  have he : t ≫ p = curry (fst _ Δ[0] ≫ component p t) := by
    apply SSet.yonedaEquiv.injective
    rw [← functionSpaceVertexEquiv_eq_yoneda_curry_fst, component, Equiv.apply_symm_apply]
  rw [prism_restrict, he, prism, uncurry_curry, ← Category.assoc, braiding_hom_fst]

private theorem prism_endpoint (i : Fin 2)
    (p : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ prism p = p ≫ arrowEndpoint _ i := by
  rw [prism, ← Category.assoc, lift_braiding_hom, ← curry_uncurry p, curry_arrowEndpoint,
    uncurry_curry]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem apex_map (p : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :
    ∃ f : (coneKan (p ≫ arrowEndpoint _ 0)).obj ⟶ (coneKan (p ≫ arrowEndpoint _ 1)).obj,
      SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan (p ≫ arrowEndpoint _ 0)).property
        (coneKan (p ≫ arrowEndpoint _ 1)).property f).edge =
          component p (simplicialJoinInr K Δ[0]) := by
  let t := simplicialJoinInr K Δ[0]
  have h (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ component p t =
      SSet.const (spaces.ofKan (coneKan (p ≫ arrowEndpoint _ i))) := by
    rw [coneKan, spaces.ofKan_vertexEquiv, colimitConeApex, ← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
      Equiv.symm_apply_apply, ← prism_endpoint]
    have a := congrArg (lift (𝟙 (Δ[0] : SSet.{u+1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ ·)
      (prism_component t p)
    rw [lift_whiskerRight_assoc, Category.id_comp, lift_snd_assoc] at a
    erw [← a, ← Category.assoc t, comp_lift, Category.comp_id, SSet.comp_const]
    rfl
  exact exists_spacesEdge _ _ _ (by rw [stdSimplex.δ_one_eq_const]; exact h 0)
    (by rw [stdSimplex.δ_zero_eq_const]; exact h 1)

/-- What remains of the strictification and colimit recognition step for a
single *unaugmented* diagram of arrows. The comparison diagram `d` need
only be equivalent to the given diagram. The two weak equivalences are
checked on the diagonals of the strict cocones, and their naturality is
checked leg by leg. No comparison with the given apex is requested. -/
def HasStrictCocones (n : ℕ) (b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) :
    Prop :=
  ∃ (d : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}))
    (c e : simplicialRightCone (simplexCategoryNerve.{u+1}).op ⟶ spaces.{u})
    (T : simplicialRightCone (simplexCategoryNerve.{u+1}).op ⊗ Δ[1] ⟶ spaces.{u})
    (g : (coneKan c).obj ⟶ (coneKan e).obj)
    (F G : BisimplicialDiagonal.Diagram.{u}) (q : F ⟶ G)
    (a : F ⟶ (Functor.const _).obj (coneKan c).obj)
    (z : G ⟶ (Functor.const _).obj (coneKan e).obj),
    AreHomotopic b d ∧ IsColimitDiagram c ∧ IsColimitDiagram e ∧
    SSet.ι₀ ≫ T = c ∧ SSet.ι₁ ≫ T = e ∧
    (simplicialRightConeDiagram.app _ ▷ Δ[1]) ≫ T = prism d ∧
    (simplicialRightConePoint.app _ ▷ Δ[1]) ≫ T = apexSide (c := c) (e := e) g ∧
    (∀ k ≤ n, simplicialGeometricWeakEquivalences (q.app (op ⦋k⦌))) ∧
    (∀ k, a.app k ≫ g = q.app k ≫ z.app k) ∧
    simplicialGeometricWeakEquivalences (BisimplicialDiagonal.augmentation F ≫ colimit.desc F ⟨_, a⟩) ∧
    simplicialGeometricWeakEquivalences (BisimplicialDiagonal.augmentation G ≫ colimit.desc G ⟨_, z⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the *given* transformation of colimits over the base equivalence,
then apply the native prism comparison. In particular `a` is not required to
be the nerve of a strict diagram. -/
theorem hasWeightedComparison_of_strictCocones {n : ℕ}
    {a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})}
    (ha : Realizes a) (hs : HasStrictCocones n a.forget) : HasWeightedComparison n a := by
  obtain ⟨d, c, e, T, g, F, G, q, l, r, hd, hc, he, h₀, h₁, hbase, hg, hq, legs, wl, wr⟩ := hs
  refine ⟨F, G, q, hq, ?_⟩
  let K := (simplexCategoryNerve.{u+1}).op
  let : FunctorToTypes.Small.{u} K := small_index
  let p := augmentedSimplicialObjectConeEquiv _ a
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u+1})) := mono_inl _ _
  obtain ⟨p', hp', h⟩ := extend_base (simplicialJoinInl K Δ[0]) p (d := d)
    (by rw [show simplicialJoinInl K Δ[0] ≫ p = _ from augmentedSimplicialObjectConeEquiv_inl a]; exact hd)
  have col (i : Fin 2) : IsColimitDiagram (p' ≫ arrowEndpoint spaces i) :=
    (isColimitDiagram_iff_of_areHomotopic (h.comp_right (arrowEndpoint _ i))).1
      ((realizes_iff a).1 ha i)
  obtain ⟨f, hf⟩ := apex_map p'
  have base : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ prism p' =
      (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ T := by
    rw [hbase, prism_restrict]
    exact congrArg prism hp'
  have apex : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ prism p' =
      apexSide (c := p' ≫ arrowEndpoint _ 0) (e := p' ≫ arrowEndpoint _ 1) f := by
    rw [prism_component, apexSide, hf]
    rfl
  have E := areHomotopic_native_of_strict_cocones (K := K) (col 0) (col 1) hc he (prism p') T
    (prism_endpoint 0 p') (prism_endpoint 1 p') h₀ h₁ base f g apex hg q l r legs wl wr
  rw [hf] at E
  have A := component_homotopic h (simplicialJoinInr K Δ[0])
  have eq : component p (simplicialJoinInr K Δ[0]) = augmentation a := by
    rw [component, show simplicialJoinInr K Δ[0] ≫ p = _ from augmentedSimplicialObjectConeEquiv_inr a]
    rfl
  rw [eq] at A
  exact E.symm.trans A.symm

/-- The outstanding spaces input, on transformations before realization. -/
def SuppliesStrictCocones (n : ℕ) : Prop :=
  ∀ b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}),
    (∀ k ≤ n, IsEquivalenceEdge ((functionSpaceVertexEquiv _ _).symm
      (SSet.yonedaEquiv (b.degree k)))) → HasStrictCocones n b

/-- The strict-cocone input suffices for the exact recognition slot in the
localization assembly. -/
theorem recognizesRealizations_of_strictCocones {n : ℕ} (s : SuppliesStrictCocones.{u} n) :
    RecognizesRealizations.{u} n :=
  fun a ha h ↦ hasWeightedComparison_of_strictCocones ha (s a.forget h)

/-- HTT 6.5.3.10, conditional only on supplying strict cocones for
unaugmented transformations in spaces. -/
theorem isNConnective_augmentation_of_strictCocones {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ) (s : SuppliesStrictCocones.{u} n)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation_of_comparison hX n (recognizesRealizations_of_strictCocones s) a ha h

/-- At degree zero it suffices to check the zeroth component. -/
theorem isNConnective_zero_augmentation_of_strictCocones {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (s : SuppliesStrictCocones.{u} 0)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : IsEquivalenceEdge (term a 0)) :
    IsNConnective 0 (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation_of_strictCocones hX 0 s a ha
    (fun _ hk ↦ (Nat.eq_zero_of_le_zero hk).symm ▸ h)

end HigherToposTheory.RealizationLocalization
