module

public import HigherToposTheory.Chapter6.RealizationPrismSlice
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.PointedRealizationTransport
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Degreewise transfer for the strict prism arrow

For [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680: if the *original* transformation of simplicial objects in
spaces is an equivalence in degree `d`, the strict component of `strictArrow`
in degree `d` is a weak equivalence.

By `componentIso` the strict component is the initial inclusion of the pointed
total over the original prism restricted to the ordinary slice `Δᵒᵖ_{/d}`.
The identity of `d` is terminal there, so its vertex is right anodyne after
the universe lift. Pointed transport is natural for this restriction, so it
suffices that the initial fibre inclusion over the single edge at `id_d` be
invertible. That edge is an equivalence, hence factors through the Kan
equivalence core, over which the pointed total is a right fibration. The
initial vertex inclusion is left anodyne, and so is its pullback.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RealizationConnectivity.PrismSupply

open RelativeNerve

local notation "P" => pointedSpacesProjection
local notation "L" => toKanHomotopyCategory

section Generic

variable {A B : SSet.{u+1}}

/-- Restricting a pointed total along a right anodyne map is invertible in
the Kan homotopy category. This generalizes the terminal-endpoint case. -/
theorem isIso_pointedTotalMap_of_rightAnodyne (q : A ⟶ spaces.{u}) (t : B ⟶ A)
    (ht : rightAnodyneExtensions t) :
    IsIso ((L).map (pointedTotalMap (t ≫ q) q t rfl)) := by
  let k : Over.mk (t ≫ q) ⟶ Over.mk q := Over.homMk t rfl
  let j := ((Over.pullback P).map k).left
  have hj : rightAnodyneExtensions j :=
    smoothMaps_of_leftFibrations leftFibrations_pointedSpacesProjection k ht
  have : IsIso ((L).map j) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _ hj)
  have e : pointedTotalMap (t ≫ q) q t rfl =
      (pullbackSymmetry P (t ≫ q)).hom ≫ j ≫ (pullbackSymmetry q P).hom := by
    apply pullback.hom_ext <;> simp [pointedTotalMap, j, k, Over.pullback_map_left]
  rw [e, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The initial inclusion of a prism is invertible as soon as it is after
restriction along a right anodyne map. Both pointed transports are compared by
`pointedPrismTransport_natural`; only terminal inclusions are inverted. -/
theorem isIso_initial_of_restrict {q r : A ⟶ spaces.{u}} {H : A ⊗ Δ[1] ⟶ spaces.{u}}
    (h₀ : SSet.ι₀ ≫ H = q) (h₁ : SSet.ι₁ ≫ H = r) (t : B ⟶ A) (ht : rightAnodyneExtensions t)
    (h : IsIso ((L).map (pointedTotalMap (t ≫ q) ((t ▷ Δ[1]) ≫ H) SSet.ι₀
      (by rw [SSet.ι₀_comp_assoc, h₀])))) :
    IsIso ((L).map (pointedTotalMap q H SSet.ι₀ h₀)) := by
  have h₀' : SSet.ι₀ ≫ (t ▷ Δ[1]) ≫ H = t ≫ q := by rw [SSet.ι₀_comp_assoc, h₀]
  have h₁' : SSet.ι₁ ≫ (t ▷ Δ[1]) ≫ H = t ≫ r := by rw [SSet.ι₁_comp_assoc, h₁]
  have := terminalIso r H h₁
  have := terminalIso (t ≫ r) ((t ▷ Δ[1]) ≫ H) h₁'
  have := isIso_pointedTotalMap_of_rightAnodyne q t ht
  have := isIso_pointedTotalMap_of_rightAnodyne r t ht
  have : IsIso (pointedPrismTransport (t ≫ q) (t ≫ r) ((t ▷ Δ[1]) ≫ H) h₀' h₁' ≫
      (L).map (pointedTotalMap (t ≫ r) ((t ▷ Δ[1]) ≫ H) SSet.ι₁ h₁')) := by
    rw [transport_fac]
    exact h
  have := IsIso.of_isIso_comp_right
    (pointedPrismTransport (t ≫ q) (t ≫ r) ((t ▷ Δ[1]) ≫ H) h₀' h₁')
    ((L).map (pointedTotalMap (t ≫ r) ((t ▷ Δ[1]) ≫ H) SSet.ι₁ h₁'))
  have : IsIso ((L).map (pointedTotalMap (t ≫ q) q t rfl) ≫
      pointedPrismTransport q r H h₀ h₁) := by
    rw [pointedPrismTransport_natural q r H h₀ h₁ t]
    infer_instance
  have := IsIso.of_isIso_comp_left ((L).map (pointedTotalMap (t ≫ q) q t rfl))
    (pointedPrismTransport q r H h₀ h₁)
  rw [← transport_fac q r H h₀ h₁]
  infer_instance

end Generic

section Point

/-- The standard identification of the edge with the cylinder on the point. -/
abbrev pointEdge : (Δ[1] : SSet.{u+1}) ⟶ (Δ[0] : SSet.{u+1}) ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)

private theorem snd_pointEdge : snd (Δ[0] : SSet.{u+1}) Δ[1] ≫ pointEdge.{u} = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [pointEdge]

/-- The edge represented by a vertex of `Fun(Δ¹, C)` corresponds to the same
morphism `Δ[1] ⟶ C` as `functionSpaceVertexEquiv.symm`. -/
theorem yonedaEquiv_symm_arrowVertexEdge {C : SSet.{u+1}}
    (v : ((ihom (Δ[1] : SSet.{u+1})).obj C) _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowVertexEdge v).edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) C).symm v := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) C).surjective v
  rw [Equiv.symm_apply_apply]
  have hf : functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) C f =
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u+1}) Δ[0] ≫ f)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ f)))) = f
  rw [Equiv.symm_apply_apply, hf, Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- Evaluating the right-cylinder prism of `b` along `pointEdge` at a point `p`
recovers the literal edge represented by `p ≫ b`. -/
theorem pointEdge_prism {K : SSet.{u+1}} (p : (Δ[0] : SSet.{u+1}) ⟶ K)
    (b : K ⟶ (ihom Δ[1]).obj spaces.{u}) :
    pointEdge.{u} ≫ (p ▷ Δ[1]) ≫ prism b =
      SSet.yonedaEquiv.symm (arrowVertexEdge (SSet.yonedaEquiv (p ≫ b))).edge := by
  have hb : lift (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ (Δ[1] ◁ p) =
      pointEdge.{u} ≫ (p ▷ Δ[1]) ≫ (β_ K Δ[1]).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [pointEdge]
  change pointEdge.{u} ≫ (p ▷ Δ[1]) ≫ (β_ K Δ[1]).hom ≫ uncurry b =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (p ≫ b)))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_left]
  simpa only [Category.assoc] using ((reassoc_of% hb) (uncurry b)).symm

/-- Over a prism factoring through the equivalence core, the initial fibre
inclusion is left anodyne, as the pointed total is a Kan fibration there. -/
private theorem isIso_initial_core (F : (Δ[0] : SSet.{u+1}) ⊗ Δ[1] ⟶
      (equivalenceCore spaces.{u} : SSet.{u+1}))
    (X : (Δ[0] : SSet.{u+1}) ⊗ Δ[1] ⟶ spaces.{u}) (hX : F ≫ (equivalenceCore spaces.{u}).ι = X)
    (q : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}) (hq : SSet.ι₀ ≫ X = q) :
    IsIso ((L).map (pointedTotalMap q X SSet.ι₀ hq)) := by
  subst hX
  let C := equivalenceCore spaces.{u}
  obtain rfl : q = (SSet.ι₀ ≫ F) ≫ C.ι := hq.symm.trans (Category.assoc _ _ _).symm
  let : (C : SSet.{u+1}).KanComplex := equivalenceCore_kanComplex spaces.{u}
  let pC := pullback.snd P C.ι
  have hl : leftFibrations pC :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback P C.ι) leftFibrations_pointedSpacesProjection
  have hK : Fibration pC := fibration_of_leftFibrations_of_kanComplex pC hl
  have hr : rightFibrations pC := (isRightFibration_iff_rightFibrations _).1
    ((fibration_iff_isLeftFibration_and_isRightFibration _).1 hK).2
  let k : Over.mk (SSet.ι₀ ≫ F) ⟶ Over.mk F := Over.homMk SSet.ι₀ rfl
  let j := ((Over.pullback pC).map k).left
  have hj : leftAnodyneExtensions j := leftAnodyne_pullback_of_rightFibrations hr k
    (leftAnodyneExtensions_initialCylinderEndpoint (Δ[0] : SSet.{u+1}))
  have : IsIso ((L).map j) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ hj)
  let Φ {Y : SSet.{u+1}} (Z : Y ⟶ (C : SSet.{u+1})) : pullback Z pC ≅ pullback P (Z ≫ C.ι) :=
    pullbackSymmetry Z pC ≪≫ pullbackLeftPullbackSndIso P C.ι Z
  have e : (Φ (SSet.ι₀ ≫ F)).hom ≫ pointedTotalMap ((SSet.ι₀ ≫ F) ≫ C.ι) (F ≫ C.ι) SSet.ι₀ hq =
      j ≫ (Φ F).hom := by
    apply pullback.hom_ext <;> simp [Φ, pC, pointedTotalMap, j, k, Over.pullback_map_left]
  have : IsIso ((L).map (Φ (SSet.ι₀ ≫ F)).hom ≫
      (L).map (pointedTotalMap ((SSet.ι₀ ≫ F) ≫ C.ι) (F ≫ C.ι) SSet.ι₀ hq)) := by
    rw [← Functor.map_comp, e, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((L).map (Φ (SSet.ι₀ ≫ F)).hom) _

/-- Over a single equivalence edge of spaces the initial fibre inclusion is
invertible in the Kan homotopy category. -/
theorem isIso_initial_of_isEquivalenceEdge (G : (Δ[0] : SSet.{u+1}) ⊗ Δ[1] ⟶ spaces.{u})
    (q : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}) (h₀ : SSet.ι₀ ≫ G = q)
    (hG : IsEquivalenceEdge (pointEdge.{u} ≫ G)) :
    IsIso ((L).map (pointedTotalMap q G SSet.ι₀ h₀)) := by
  let g : (Δ[1] : SSet.{u+1}) ⟶ (equivalenceCore spaces.{u} : SSet.{u+1}) :=
    Subcomplex.lift (pointEdge.{u} ≫ G) (by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact (edge_mem_equivalenceCore_iff_isIso_homMk
        (Edge.mk' (SSet.yonedaEquiv (pointEdge.{u} ≫ G)))).2 hG)
  have hg : g ≫ (equivalenceCore spaces.{u}).ι = pointEdge.{u} ≫ G := Subcomplex.lift_ι _ _
  refine isIso_initial_core (snd _ _ ≫ g) G ?_ q h₀
  rw [Category.assoc, hg, ← Category.assoc, snd_pointEdge, Category.id_comp]

end Point

section Slice

attribute [local instance] smallTotal smallCylinder

set_option backward.isDefEq.respectTransparency false in
theorem rightAnodyne_terminalIdentity (c : Index.{u}) :
    rightAnodyneExtensions (terminalIdentity c) := by
  have ht : IsFinal (nerve (Over c)) (nerveEquiv.symm (Over.mk (𝟙 c))) :=
    (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Over.mkIdTerminal⟩
  exact ht.rightAnodyneExtensions_point

/-- The vertex `id_c` of the lifted ordinary slice `Δᵒᵖ_{/c}`. -/
abbrev sliceTerminal (c : Index.{u}) :
    (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj (nerve (Over c)) :=
  (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map (terminalIdentity c)

/-- The terminal vertex stays right anodyne after the universe lift, by
invariance of cofinality and HTT 4.1.1.3(4) for monomorphisms. -/
theorem rightAnodyne_sliceTerminal (c : Index.{u}) :
    rightAnodyneExtensions (sliceTerminal c) := by
  have h₁ : IsCofinal (terminalIdentity c) := isCofinal_of_isRightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyne_terminalIdentity c))
  have h₂ : IsCofinal ((SSet.uliftFunctor.{u+1,u}).map (terminalIdentity c)) :=
    (isCofinal_cofinalLift_iff _).2 h₁
  let : PreservesLimitsOfShape WalkingCospan (SSet.uliftFunctor.{u+1,u}) := by
    unfold SSet.uliftFunctor; infer_instance
  have : Mono (terminalIdentity c) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono ((SSet.uliftFunctor.{u+1,u}).map (terminalIdentity c)) := inferInstance
  have h₃ := (isRightAnodyne_iff_rightAnodyneExtensions _).1
    ((isCofinal_iff_isRightAnodyne_of_mono _).1 h₂)
  exact rightFibrations.llp.comp_mem _ _ (MorphismProperty.llp_of_isIso _ _) h₃

variable {K : SSet.{u+1}} (e : K ≅ Base.{u}) (b : K ⟶ (ihom Δ[1]).obj spaces.{u})

/-- The component at the vertex `c` of the *original* transformation `b`,
an edge of spaces. The vertex is `id_c`, mapped to `K` along the slice. -/
abbrev vertexEdge (c : Index.{u}) : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u} :=
  pointEdge.{u} ≫ ((sliceTerminal c ≫ sliceMap e c) ▷ Δ[1]) ≫ prism b

theorem isIso_restrictedInclusion (c : Index.{u}) (hc : IsEquivalenceEdge (vertexEdge e b c)) :
    IsIso ((L).map (restrictedInclusion b (sliceMap e c))) := by
  let i := sliceMap e c
  let t := sliceTerminal c
  refine isIso_initial_of_restrict (restriction_zero b i) (SSet.ι₁_comp_assoc i (prism b)) t
    (rightAnodyne_sliceTerminal c) ?_
  apply isIso_initial_of_isEquivalenceEdge
  rw [vertexEdge, MonoidalCategory.comp_whiskerRight, Category.assoc] at hc
  exact hc

variable [FunctorToTypes.Small.{u} K]

/-- **Degreewise transfer.** An equivalence of the original transformation at
the vertex `c` makes the strict component at `c` a weak equivalence. -/
theorem weak_app (c : Index.{u}) (hc : IsEquivalenceEdge (vertexEdge e b c)) :
    simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map (overMap P e b)).app c) := by
  have hw : simplicialGeometricWeakEquivalences (restrictedInclusion b (sliceMap e c)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (isIso_restrictedInclusion e b c hc)
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1
    ((simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (componentIso e c b)).2 hw)

end Slice

section Spaces

attribute [local instance] smallIndex smallTotal smallCylinder

/-- Projecting the terminal identity of the ordinary slice at `[d]` through
`indexIso` evaluates a simplicial object at its literal degree `d`. -/
theorem sliceTerminal_indexIso_degree
    (b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) (d : ℕ) :
    (sliceTerminal (AsSmall.up.obj (op ⦋d⦌)) ≫
      sliceMap indexIso (AsSmall.up.obj (op ⦋d⦌))) ≫ b = b.degree d := by
  let c : Index.{u} := AsSmall.up.obj (op ⦋d⦌)
  have hp : sliceTerminal c ≫ sliceMap indexIso c =
      ((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map (nervePoint c)) ≫
        indexIso.inv := by
    rw [sliceTerminal, sliceMap, Category.assoc,
      ← Category.assoc ((SSet.uliftFunctor.{u+1,u}).map _),
      ← Functor.map_comp, terminalIdentity_forget, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [hp, Category.assoc, SimplicialObjectIn.yonedaEquiv_degree, SSet.yonedaEquiv_comp]
  refine congrArg (b.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  have hpt (z : (Δ[0] : SSet.{u}) _⦋0⦌) : ((nervePoint c).app (op ⦋0⦌) z).obj 0 = c := by
    have hz : z = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    rw [hz]
    change (SSet.yonedaEquiv (nervePoint c)).obj 0 = c
    erw [Equiv.apply_symm_apply]
    rfl
  refine (nerveOpIso_hom_app_obj _ _ 0).trans ?_
  exact congrArg (fun x : Index.{u} ↦ (AsSmall.up.op.obj (AsSmall.down.obj x)).unop) (hpt _)

/-- At `[d]`, `vertexEdge indexIso b` is the literal `arrowVertexEdge` of `b.degree d`. -/
theorem vertexEdge_indexIso_eq_arrowVertexEdge
    (b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) (d : ℕ) :
    vertexEdge indexIso b (AsSmall.up.obj (op ⦋d⦌)) =
      SSet.yonedaEquiv.symm (arrowVertexEdge (SSet.yonedaEquiv (b.degree d))).edge := by
  rw [vertexEdge, pointEdge_prism, sliceTerminal_indexIso_degree]

/-- At `[d]`, `vertexEdge indexIso b` is the simplicial map `Δ[1] ⟶ spaces`
classified by `b.degree d` under `functionSpaceVertexEquiv`. -/
theorem vertexEdge_indexIso_eq_functionSpaceVertexEquiv
    (b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) (d : ℕ) :
    vertexEdge indexIso b (AsSmall.up.obj (op ⦋d⦌)) =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
        (SSet.yonedaEquiv (b.degree d)) := by
  rw [vertexEdge_indexIso_eq_arrowVertexEdge, yonedaEquiv_symm_arrowVertexEdge]

/-- The strict arrow of an arbitrary original transformation of simplicial
objects in spaces is a weak equivalence in every degree in which the original
component is an equivalence. -/
theorem strictArrow_weak (b : (simplexCategoryNerve.{u+1}).op ⟶ (ihom Δ[1]).obj spaces.{u})
    (k : SimplexCategoryᵒᵖ) (hk : IsEquivalenceEdge (vertexEdge indexIso b (AsSmall.up.obj k))) :
    simplicialGeometricWeakEquivalences ((strictArrow b).app k) :=
  weak_app indexIso b (AsSmall.up.obj k) hk

/-- Degreewise transfer directly from the Book's `SimplicialObjectIn.degree`. -/
theorem strictArrow_weak_degree
    (b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) (d : ℕ)
    (hd : IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv (b.degree d)))) :
    simplicialGeometricWeakEquivalences ((strictArrow b).app (op ⦋d⦌)) := by
  apply strictArrow_weak
  rwa [vertexEdge_indexIso_eq_functionSpaceVertexEquiv]

/-- **HTT Lemma 6.5.3.10 in spaces, for the actual apex.** Let `α` be an
arbitrary transformation of colimit cones of simplicial objects of spaces whose
components in degrees `≤ n` are equivalences. Then its apex edge is
`n`-connective. No strictness of `α` is assumed. -/
theorem isNConnective_apex
    (α : simplicialRightCone (simplexCategoryNerve.{u+1}).op ⟶ (ihom Δ[1]).obj spaces.{u})
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → IsEquivalenceEdge (vertexEdge indexIso
      (simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ α)
      (AsSmall.up.obj (op ⦋d⦌)))) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (arrowVertexEdge (colimitConeApex (K := (simplexCategoryNerve.{u+1}).op) α)) :=
  isNConnective_of_equivalent_realizationEdge _ n (fun d hd ↦ strictArrow_weak _ _ (h d hd)) _
    (areHomotopic_apex_realizationEdge α h₀ h₁).symm

/-- `isNConnective_apex` with the degreewise equivalence hypothesis written in
terms of `SimplicialObjectIn.degree` and `functionSpaceVertexEquiv`. -/
theorem isNConnective_apex_of_degree
    (α : simplicialRightCone (simplexCategoryNerve.{u+1}).op ⟶ (ihom Δ[1]).obj spaces.{u})
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
        (SSet.yonedaEquiv
          (SimplicialObjectIn.degree
            (simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ α) d)))) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (arrowVertexEdge (colimitConeApex (K := (simplexCategoryNerve.{u+1}).op) α)) :=
  isNConnective_apex α h₀ h₁ n fun d hd ↦ by
    rw [vertexEdge_indexIso_eq_functionSpaceVertexEquiv]
    exact h d hd

/-- For an augmented simplicial arrow in spaces whose endpoints are geometric
realizations, the weighted realization edge of `strictArrow a.forget` agrees up
to equivalence with the literal augmentation edge at the empty ordinal. -/
theorem areHomotopic_augmentation_realizationEdge
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}))
    (ha : ∀ i : Fin 2, IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (a ≫ arrowEndpoint spaces.{u} i))
      (a ≫ arrowEndpoint spaces.{u} i)) :
    AreHomotopic (SSet.yonedaEquiv.symm (realizationEdge (strictArrow a.forget)).edge)
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
        (SSet.yonedaEquiv a.augmentationVertex)) := by
  let α := augmentedSimplicialObjectConeEquiv _ a
  have hcol (i : Fin 2) : IsColimitDiagram (α ≫ arrowEndpoint spaces.{u} i) := by
    have hi := (ha i).2
    rwa [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
      ← augmentedSimplicialObjectConeEquiv_apply] at hi
  have he := (areHomotopic_apex_realizationEdge α (hcol 0) (hcol 1)).symm
  have hbase : simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ α = a.forget :=
    augmentedSimplicialObjectConeEquiv_inl a
  have hapex : colimitConeApex (K := (simplexCategoryNerve.{u+1}).op) α =
      SSet.yonedaEquiv a.augmentationVertex := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ α) = _
    rw [augmentedSimplicialObjectConeEquiv_inr]
  rw [hbase, hapex, yonedaEquiv_symm_arrowVertexEdge] at he
  exact he

/-- Direct weighted realization comparison for an arbitrary augmented simplicial
arrow in spaces realizing both endpoints (`RecognizesRealizations` input to the
localization proof of HTT Lemma 6.5.3.10). -/
theorem exists_weightedComparison_augmented
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}))
    (ha : ∀ i : Fin 2, IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (a ≫ arrowEndpoint spaces.{u} i))
      (a ≫ arrowEndpoint spaces.{u} i))
    (n : ℕ)
    (h : ∀ k ≤ n, IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
        (SSet.yonedaEquiv (a.forget.degree k)))) :
    ∃ (F G : BisimplicialDiagonal.Diagram.{u}) (g : F ⟶ G),
      (∀ k ≤ n, simplicialGeometricWeakEquivalences (g.app (op ⦋k⦌))) ∧
      AreHomotopic (SSet.yonedaEquiv.symm (realizationEdge g).edge)
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
          (SSet.yonedaEquiv a.augmentationVertex)) :=
  ⟨_, _, strictArrow a.forget,
    fun k hk ↦ strictArrow_weak_degree a.forget k (h k hk),
    areHomotopic_augmentation_realizationEdge a ha⟩

/-- **HTT Lemma 6.5.3.10 in spaces, on augmented simplicial objects.** Let `a`
be an augmented simplicial object in `Fun(Δ¹, spaces)` whose two endpoints are
geometric realizations and whose components in degrees `≤ n` are equivalences.
Then its augmentation arrow at the empty ordinal is `n`-connective. -/
theorem isNConnective_augmentation_spaces
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}))
    (ha : ∀ i : Fin 2, IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (a ≫ arrowEndpoint spaces.{u} i))
      (a ≫ arrowEndpoint spaces.{u} i))
    (n : ℕ)
    (h : ∀ k ≤ n, IsEquivalenceEdge
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
        (SSet.yonedaEquiv (a.forget.degree k)))) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)) := by
  refine isNConnective_of_equivalent_realizationEdge (strictArrow a.forget) n
    (fun k hk ↦ strictArrow_weak_degree a.forget k (h k hk)) _ ?_
  rw [yonedaEquiv_symm_arrowVertexEdge]
  exact areHomotopic_augmentation_realizationEdge a ha

end Spaces

end HigherToposTheory.RealizationConnectivity.PrismSupply
