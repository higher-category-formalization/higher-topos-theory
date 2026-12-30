module

import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryAssembly

/-!
# Uniqueness of the Cartesian-source mate component and coherent mate criteria

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). On the source side
of the original hemisphere boundary sequence:

1. **Uniqueness of the Cartesian-source comparison class**: for a fixed
   associated right pullback functor and Cartesian cylinder `(F, Hc, hHc)` over
   the first edge `f`, every `T : OriginalCartesianSourceClass f F Hc a b U`
   determines the same isomorphism class `HomotopyCategory.homMk T.edge`.
   Consequently, fixing `B.comparison = T.edge` via
   `exists_originalTriangleBoundary_with_cartesianSource` makes
   `strictProductProjectionIsoOf` and `transportMateComponent` canonical and
   independent of the outer-horn lift `T` and boundary record `B`, eliminating
   the source-automorphism twist obstruction.
2. **Choice-free coherent functor homotopy vs `Prop`-truncated `AreHomotopic`**:
   a data-carrying equivalence `Φ : CoherentFunctorHomotopy L R` in
   `functorSimplicialSet D E` refines `AreHomotopic L R` with choice-free vertex
   components `Φ.component a` and arrow comparisons `Φ.arrowIso s` natural in
   every edge `s : Edge a b`, whereas `(arrow_iso_of_areHomotopic mate _).some`
   in `strictProductProjectionIso` is proof-irrelevant in `mate`.
3. **Cartesian-source boundary assembly**: combines
   `exists_originalTriangleBoundary_with_cartesianSource`,
   `selectedMate_hasFixedSphereTransport_iff`, and
   `exists_originalHemisphereIdentityComparison_of_jointFinal` on
   `B.comparison = T.edge` for `(F, Hc, hHc)`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section CartesianSourceUniqueness

private theorem lastOuterHornFinalEdge_one_eq :
    lastOuterHornFinalEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
  apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
  refine (lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← CategoryTheory.Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem stdSimplex_map_eq {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌} (h : f = g) :
    (stdSimplex.map f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) = stdSimplex.map g :=
  congrArg stdSimplex.map h

set_option maxHeartbeats 1200000 in
/-- Two Cartesian lift source triangles with the same long face and the same
Cartesian last face determine the exact same vertical comparison class in the
homotopy category of the fiber. -/
theorem CartesianLiftSourceTriangle.edge_homMk_eq {E S : SSet.{u}}
    {p : E ⟶ S} (hp : IsCartesianFibration p) {u₀ u₁ : (Δ[1] : SSet.{u}) ⟶ E}
    (h₁ : IsCartesianEdge p u₁) {b : (Δ[1] : SSet.{u}) ⟶ S}
    {a : (Δ[0] : SSet.{u}) ⟶ S} {j k : (Δ[0] : SSet.{u}) ⟶ pullback p a}
    (T₁ T₂ : CartesianLiftSourceTriangle p u₀ u₁ b j k) :
    HomotopyCategory.homMk T₁.edge = HomotopyCategory.homMk T₂.edge := by
  let : InnerFibration p := hp.innerFibration
  let : (pullback p a).Quasicategory := quasicategory_of_innerFibration (pullback.snd p a)
  have hj : j = stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm T₁.edge.edge := by
    rw [T₁.edge.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hj_fst : j ≫ pullback.fst p a = stdSimplex.δ (1 : Fin 2) ≫ u₀ := by
    rw [hj, Category.assoc, T₁.first, ← Category.assoc]
    have hd : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.map_comp _ _).symm.trans
        ((stdSimplex_map_eq (by decide)).trans (stdSimplex.map_comp _ _))
    rw [hd, Category.assoc]
    exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) T₁.long
  have hu₀ : u₀ ≫ p = b := by
    have h₁' := congrArg (· ≫ p) T₁.long.symm
    rw [Category.assoc, T₁.base, ← Category.assoc] at h₁'
    have hd : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 _ :=
      (stdSimplex.map_comp _ _).symm.trans
        ((stdSimplex_map_eq (by decide)).trans (CategoryTheory.Functor.map_id _ _))
    rwa [hd, Category.id_comp] at h₁'
  have ha : stdSimplex.δ (1 : Fin 2) ≫ b = a := by
    have hjsnd : j ≫ pullback.snd p a = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hu₀, ← Category.assoc, ← hj_fst, Category.assoc, pullback.condition,
      ← Category.assoc, hjsnd, Category.id_comp]
  let faces : ∀ (m : Fin 4), m ≠ 3 → ((Δ[2] : SSet.{u}) ⟶ E) := fun m _ =>
    if m = 0 then T₂.triangle else if m = 1 then T₁.triangle else stdSimplex.σ (0 : Fin 2) ≫ u₀
  have hcompat : horn.IsCompatible (i := (3 : Fin 4)) faces := by
    have h₀₁ : stdSimplex.δ (0 : Fin 3) ≫ T₂.triangle = stdSimplex.δ (0 : Fin 3) ≫ T₁.triangle :=
      T₂.last.trans T₁.last.symm
    have h₀₂ : stdSimplex.δ (1 : Fin 3) ≫ T₂.triangle =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
      have hd : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
          𝟙 _ :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (CategoryTheory.Functor.map_id _ _))
      rw [T₂.long, ← Category.assoc, hd, Category.id_comp]
    have h₁₂ : stdSimplex.δ (1 : Fin 3) ≫ T₁.triangle =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
      have hd : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
          𝟙 _ :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (CategoryTheory.Functor.map_id _ _))
      rw [T₁.long, ← Category.assoc, hd, Category.id_comp]
    rw [horn.isCompatible_iff]
    intro m n hm hn hmn
    fin_cases m <;> fin_cases n
    · exact absurd hmn (by decide)
    · exact h₀₁
    · exact h₀₂
    · exact (hn rfl).elim
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact h₁₂
    · exact (hn rfl).elim
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact (hn rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
  let d := hcompat.desc
  have f₀ : horn.ι (3 : Fin 4) 0 (by decide) ≫ d = T₂.triangle := by
    simpa only [d, faces, ite_true] using hcompat.ι_desc 0 (by decide)
  have f₁ : horn.ι (3 : Fin 4) 1 (by decide) ≫ d = T₁.triangle := by
    simpa only [d, faces, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true] using
      hcompat.ι_desc 1 (by decide)
  have f₂ : horn.ι (3 : Fin 4) 2 (by decide) ≫ d = stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
    simpa only [d, faces, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      ite_false] using hcompat.ι_desc 2 (by decide)
  let c₃ : (Δ[3] : SSet.{u}) ⟶ S := stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ b
  have sq : CommSq d Λ[3, (3 : Fin 4)].ι p c₃ := ⟨by
    apply horn.hom_ext'
    intro m hm
    rw [← Category.assoc, show horn.ι (3 : Fin 4) m hm ≫ d = faces m hm from hcompat.ι_desc m hm,
      ← Category.assoc, horn.ι_ι]
    fin_cases m
    · change T₂.triangle ≫ p = stdSimplex.δ (0 : Fin 4) ≫ c₃
      rw [T₂.base]
      dsimp only [c₃]
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 4))]
      have hd : (stdSimplex.δ (0 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) =
          𝟙 _ :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (CategoryTheory.Functor.map_id _ _))
      rw [hd, Category.id_comp]
    · change T₁.triangle ≫ p = stdSimplex.δ (1 : Fin 4) ≫ c₃
      rw [T₁.base]
      dsimp only [c₃]
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 4))]
      have hd : (stdSimplex.δ (1 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) =
          𝟙 _ :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (CategoryTheory.Functor.map_id _ _))
      rw [hd, Category.id_comp]
    · change (stdSimplex.σ (0 : Fin 2) ≫ u₀) ≫ p = stdSimplex.δ (2 : Fin 4) ≫ c₃
      rw [Category.assoc, hu₀]
      dsimp only [c₃]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simpa only [CategoryTheory.Functor.map_comp, CosimplicialObject.δ, CosimplicialObject.σ,
        Category.assoc] using
        (stdSimplex_map_eq (f := SimplexCategory.σ (0 : Fin 2))
          (g := (SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.σ (0 : Fin 3)) ≫
            SimplexCategory.σ (0 : Fin 2)) (by decide))
    · exact (hm rfl).elim⟩
  have hfinal : lastOuterHornFinalEdge 1 ≫ d = u₁ := by
    rw [lastOuterHornFinalEdge_one_eq, Category.assoc, f₀, T₂.last]
  obtain ⟨l⟩ :=
    ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p u₁).1 h₁ 1 sq hfinal).exists_lift
  have hfac : Λ[2 + 1, (3 : Fin 4)].ι ≫ l.l = d := l.fac_left
  have hl₀ : stdSimplex.δ (0 : Fin 4) ≫ l.l = T₂.triangle := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 0 (by decide), hfac, f₀]
  have hl₁ : stdSimplex.δ (1 : Fin 4) ≫ l.l = T₁.triangle := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 1 (by decide), hfac, f₁]
  have hl₂ : stdSimplex.δ (2 : Fin 4) ≫ l.l = stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 2 (by decide), hfac, f₂]
  let w := stdSimplex.δ (3 : Fin 4) ≫ l.l
  have hw : w ≫ p = SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}) ≫ a := by
    dsimp only [w]
    rw [Category.assoc, l.fac_right, ← ha]
    dsimp only [c₃]
    simp only [← Category.assoc]
    congr 1
    have h₁' : (stdSimplex.δ (3 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) ≫
        stdSimplex.σ (0 : Fin 2) =
        (stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1)) ≫ stdSimplex.δ (1 : Fin 2) := by
      simpa only [CategoryTheory.Functor.map_comp, CosimplicialObject.δ, CosimplicialObject.σ,
        Category.assoc] using
        (stdSimplex_map_eq (f := SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.σ (0 : Fin 3) ≫
            SimplexCategory.σ (0 : Fin 2))
          (g := (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) ≫
            SimplexCategory.δ (1 : Fin 2)) (by decide))
    rw [Category.assoc (stdSimplex.δ (3 : Fin 4)), h₁']
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let W := pullback.lift w (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) hw
  have hW₂ : stdSimplex.δ (2 : Fin 3) ≫ W =
      SSet.yonedaEquiv.symm (Edge.id (SSet.yonedaEquiv j)).edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      dsimp only [w]
      have hd₁ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (stdSimplex.map_comp _ _))
      have hd₂ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (stdSimplex.map_comp _ _))
      rw [← Category.assoc, hd₁, Category.assoc, hl₂, ← Category.assoc, hd₂, Category.assoc,
        ← hj_fst, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
        Equiv.symm_apply_apply, Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hW₀ : stdSimplex.δ (0 : Fin 3) ≫ W = SSet.yonedaEquiv.symm T₂.edge.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, T₂.first]
      dsimp only [w]
      have hd : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (stdSimplex.map_comp _ _))
      rw [← Category.assoc, hd, Category.assoc, hl₀]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hW₁ : stdSimplex.δ (1 : Fin 3) ≫ W = SSet.yonedaEquiv.symm T₁.edge.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, T₁.first]
      dsimp only [w]
      have hd : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) :=
        (stdSimplex.map_comp _ _).symm.trans
          ((stdSimplex_map_eq (by decide)).trans (stdSimplex.map_comp _ _))
      rw [← Category.assoc, hd, Category.assoc, hl₁]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcomp := compStructOfFaces W hW₂ hW₀ hW₁
  have hEq := HomotopyCategory.homMk_comp_homMk hcomp
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hEq
  exact hEq.symm

/-- For a fixed associated right pullback functor and Cartesian cylinder
`(F, Hc, hHc)`, every `OriginalCartesianSourceClass` witness determines the
same source-comparison class in `HomotopyCategory (pointSlice C x)`. -/
theorem OriginalCartesianSourceClass.edge_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y : C _⦋0⦌} (f : Edge x y)
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    {a : (pointSlice C y) _⦋0⦌} {b : (pointSlice C x) _⦋0⦌}
    {U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (T₁ T₂ : OriginalCartesianSourceClass f F Hc a b U) :
    HomotopyCategory.homMk T₁.edge = HomotopyCategory.homMk T₂.edge := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let c := SSet.yonedaEquiv
    (pointClass a ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm))
  have hCart : IsCartesianEdge p (pullbackCylinderComponent f F Hc a) :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f₁)
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)).1 (hHc c)
  have hTri := CartesianLiftSourceTriangle.edge_homMk_eq hC hCart T₁.triangle T₂.triangle
  have hOfEq {u v u' v' : (fixedTargetArrowFiber (pointClass x)) _⦋0⦌}
      (e₁ e₂ : Edge u v) (hu : u = u') (hv : v = v')
      (he : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
      HomotopyCategory.homMk (e₁.ofEq hu hv) = HomotopyCategory.homMk (e₂.ofEq hu hv) := by
    subst u' v'
    have h₁ : e₁.ofEq rfl rfl = e₁ := Edge.ext rfl
    have h₂ : e₂.ofEq rfl rfl = e₂ := Edge.ext rfl
    rw [h₁, h₂, he]
  let W := mapHomotopyCategory (fixedTargetMap x)
  let : W.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber
        (pointClass x))).isEquivalence_mapHomotopyCategory
  apply W.map_injective
  rw [T₁.edge_class, T₂.edge_class]
  exact hOfEq T₁.triangle.edge T₂.triangle.edge _ _ hTri

end CartesianSourceUniqueness

section CoherentMate

/-- A data-carrying equivalence between two simplicial functors `L, R : D ⟶ E`
in the homotopy category of `functorSimplicialSet D E`, refining the
`Prop`-valued predicate `AreHomotopic L R` without `Classical.choice`. -/
structure CoherentFunctorHomotopy {D E : SSet.{u}} (L R : D ⟶ E) where
  iso : HomotopyCategory.mk ((functorSimplicialSetVertexEquiv D E).symm L) ≅
    HomotopyCategory.mk ((functorSimplicialSetVertexEquiv D E).symm R)

theorem CoherentFunctorHomotopy.areHomotopic {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) : AreHomotopic L R :=
  ⟨Φ.iso⟩

theorem areHomotopic_iff_nonempty_coherentFunctorHomotopy {D E : SSet.{u}} (L R : D ⟶ E) :
    AreHomotopic L R ↔ Nonempty (CoherentFunctorHomotopy L R) :=
  ⟨fun ⟨e⟩ => ⟨⟨e⟩⟩, fun ⟨Φ⟩ => Φ.areHomotopic⟩

private theorem pre_functorVertex_edge {D E : SSet.{u}} (F : D ⟶ E)
    {a b : D _⦋0⦌} (s : Edge a b) :
    ((MonoidalClosed.pre (SSet.yonedaEquiv.symm s.edge)).app E).app (Opposite.op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv D E).symm F) =
      SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) E
        (SSet.yonedaEquiv.symm (s.map F).edge) := by
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    SSet.functionSpaceVertexEquiv_pre, Edge.map_edge, SSet.yonedaEquiv_symm_comp]

private noncomputable def mapIsoVertices {A B : SSet.{u}} (F : A ⟶ B) {x y : A _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (F.app (Opposite.op ⦋0⦌) x) ≅
      HomotopyCategory.mk (F.app (Opposite.op ⦋0⦌) y) :=
  (mapHomotopyCategory F).mapIso e

private noncomputable def comparisonMapIso {E : SSet.{u}}
    {x y : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    Arrow.mk (HomotopyCategory.homMk (evaluatedEdge x)) ≅
      Arrow.mk (HomotopyCategory.homMk (evaluatedEdge y)) :=
  (comparison E).mapIso e

/-- Choice-free arrow comparison induced on any edge `s : Edge a b` of `D` by a
data-carrying coherent functor homotopy `Φ : CoherentFunctorHomotopy L R`. -/
def CoherentFunctorHomotopy.arrowIso {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) {a b : D _⦋0⦌} (s : Edge a b) :
    Arrow.mk (HomotopyCategory.homMk (s.map L)) ≅
      Arrow.mk (HomotopyCategory.homMk (s.map R)) :=
  let j := SSet.yonedaEquiv.symm s.edge
  let e : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) E
        (SSet.yonedaEquiv.symm (s.map L).edge)) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) E
        (SSet.yonedaEquiv.symm (s.map R).edge)) :=
    eqToIso (congrArg HomotopyCategory.mk (pre_functorVertex_edge L s).symm) ≪≫
      mapIsoVertices ((MonoidalClosed.pre j).app E) Φ.iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk (pre_functorVertex_edge R s))
  eqToIso (comparison_obj_edge (s.map L)).symm ≪≫
    comparisonMapIso e ≪≫
    eqToIso (comparison_obj_edge (s.map R))

/-- Choice-free vertex component of a data-carrying coherent functor homotopy. -/
def CoherentFunctorHomotopy.component {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) (a : D _⦋0⦌) :
    HomotopyCategory.mk (L.app _ a) ≅ HomotopyCategory.mk (R.app _ a) :=
  Arrow.leftFunc.mapIso (Φ.arrowIso (Edge.id a))

private theorem pre_comp_arrowEndpoint_eq {D E : SSet.{u}}
    (j₁ j₂ : (Δ[1] : SSet.{u}) ⟶ D) (i₁ i₂ : Fin 2)
    (h : (SSet.const (stdSimplex.obj₀Equiv.symm i₁) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ j₁ =
      SSet.const (stdSimplex.obj₀Equiv.symm i₂) ≫ j₂) :
    (MonoidalClosed.pre j₁).app E ≫ arrowEndpoint E i₁ =
      (MonoidalClosed.pre j₂).app E ≫ arrowEndpoint E i₂ := by
  have hpre (j : (Δ[1] : SSet.{u}) ⟶ D) : (MonoidalClosed.pre j).app E =
      MonoidalClosed.curry ((j ▷ (ihom D).obj E) ≫ (ihom.ev D).app E) := rfl
  rw [hpre j₁, hpre j₂, curry_arrowEndpoint, curry_arrowEndpoint,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_fst, lift_fst_assoc]
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from ((ihom D).obj E)),
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from ((ihom D).obj E)),
      Category.assoc, Category.assoc, h]
  · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_snd, lift_snd]

private theorem mapHomotopyCategory_comp_map {A B C : SSet.{u}} (F : A ⟶ B) (G : B ⟶ C)
    {x y : A.HomotopyCategory} (f : x ⟶ y) :
    (mapHomotopyCategory G).map ((mapHomotopyCategory F).map f) =
      (mapHomotopyCategory (F ≫ G)).map f := by
  induction f using HomotopyCategory.hom_rec with
  | homMk e =>
    simp only [mapHomotopyCategory_map_homMk]
    rfl
  | comp f g hf hg =>
    simp only [Functor.map_comp, hf, hg]

theorem CoherentFunctorHomotopy.arrowIso_left {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) {a b : D _⦋0⦌} (s : Edge a b) :
    Arrow.leftFunc.mapIso (Φ.arrowIso s) = Φ.component a := by
  apply Iso.ext
  have hj : (MonoidalClosed.pre (SSet.yonedaEquiv.symm s.edge)).app E ≫ arrowEndpoint E 0 =
      (MonoidalClosed.pre (SSet.yonedaEquiv.symm (Edge.id a).edge)).app E ≫ arrowEndpoint E 0 := by
    apply pre_comp_arrowEndpoint_eq
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
    rw [h₀, s.δ_one_yonedaEquiv_symm, (Edge.id a).δ_one_yonedaEquiv_symm]
  have hleft {X Y : Arrow E.HomotopyCategory} (h : X = Y) :
      (eqToHom h).left = eqToHom (congrArg Arrow.left h) := by
    subst h; rfl
  dsimp only [CoherentFunctorHomotopy.component, CoherentFunctorHomotopy.arrowIso,
    comparisonMapIso, mapIsoVertices, Functor.mapIso_hom, Arrow.leftFunc_map, Iso.trans_hom]
  simp only [Arrow.comp_left, Functor.map_comp, comparison_map_left, eqToIso.hom,
    eqToHom_map, hleft, mapHomotopyCategory_comp_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  have hmap {F₁ F₂ : (ihom D).obj E ⟶ E} (hF : F₁ = F₂)
      (hL₁ : HomotopyCategory.mk (L.app _ a) =
        HomotopyCategory.mk (F₁.app _ ((functorSimplicialSetVertexEquiv D E).symm L)))
      (hR₁ : HomotopyCategory.mk (F₁.app _ ((functorSimplicialSetVertexEquiv D E).symm R)) =
        HomotopyCategory.mk (R.app _ a))
      (hL₂ : HomotopyCategory.mk (L.app _ a) =
        HomotopyCategory.mk (F₂.app _ ((functorSimplicialSetVertexEquiv D E).symm L)))
      (hR₂ : HomotopyCategory.mk (F₂.app _ ((functorSimplicialSetVertexEquiv D E).symm R)) =
        HomotopyCategory.mk (R.app _ a)) :
      eqToHom hL₁ ≫ (mapHomotopyCategory F₁).map Φ.iso.hom ≫ eqToHom hR₁ =
        eqToHom hL₂ ≫ (mapHomotopyCategory F₂).map Φ.iso.hom ≫ eqToHom hR₂ := by
    subst hF; rfl
  exact hmap hj _ _ _ _

theorem CoherentFunctorHomotopy.arrowIso_right {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) {a b : D _⦋0⦌} (s : Edge a b) :
    Arrow.rightFunc.mapIso (Φ.arrowIso s) = Φ.component b := by
  apply Iso.ext
  have hj : (MonoidalClosed.pre (SSet.yonedaEquiv.symm s.edge)).app E ≫ arrowEndpoint E 1 =
      (MonoidalClosed.pre (SSet.yonedaEquiv.symm (Edge.id b).edge)).app E ≫ arrowEndpoint E 0 := by
    apply pre_comp_arrowEndpoint_eq
    have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := stdSimplex.δ_zero_eq_const.symm
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
    rw [h₁, h₀, s.δ_zero_yonedaEquiv_symm, (Edge.id b).δ_one_yonedaEquiv_symm]
  have hright {X Y : Arrow E.HomotopyCategory} (h : X = Y) :
      (eqToHom h).right = eqToHom (congrArg Arrow.right h) := by
    subst h; rfl
  have hleft {X Y : Arrow E.HomotopyCategory} (h : X = Y) :
      (eqToHom h).left = eqToHom (congrArg Arrow.left h) := by
    subst h; rfl
  dsimp only [CoherentFunctorHomotopy.component, CoherentFunctorHomotopy.arrowIso,
    comparisonMapIso, mapIsoVertices, Functor.mapIso_hom, Arrow.rightFunc_map, Arrow.leftFunc_map,
    Iso.trans_hom]
  simp only [Arrow.comp_right, Arrow.comp_left, Functor.map_comp, comparison_map_right,
    comparison_map_left, eqToIso.hom, eqToHom_map, hright, hleft, mapHomotopyCategory_comp_map,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hmap {F₁ F₂ : (ihom D).obj E ⟶ E} (hF : F₁ = F₂)
      (hL₁ : HomotopyCategory.mk (L.app _ b) =
        HomotopyCategory.mk (F₁.app _ ((functorSimplicialSetVertexEquiv D E).symm L)))
      (hR₁ : HomotopyCategory.mk (F₁.app _ ((functorSimplicialSetVertexEquiv D E).symm R)) =
        HomotopyCategory.mk (R.app _ b))
      (hL₂ : HomotopyCategory.mk (L.app _ b) =
        HomotopyCategory.mk (F₂.app _ ((functorSimplicialSetVertexEquiv D E).symm L)))
      (hR₂ : HomotopyCategory.mk (F₂.app _ ((functorSimplicialSetVertexEquiv D E).symm R)) =
        HomotopyCategory.mk (R.app _ b)) :
      eqToHom hL₁ ≫ (mapHomotopyCategory F₁).map Φ.iso.hom ≫ eqToHom hR₁ =
        eqToHom hL₂ ≫ (mapHomotopyCategory F₂).map Φ.iso.hom ≫ eqToHom hR₂ := by
    subst hF; rfl
  exact hmap hj _ _ _ _

/-- The vertex components of a data-carrying coherent functor homotopy commute
with the homotopy classes of every mapped edge `s : Edge a b`. -/
theorem CoherentFunctorHomotopy.component_naturality {D E : SSet.{u}} {L R : D ⟶ E}
    (Φ : CoherentFunctorHomotopy L R) {a b : D _⦋0⦌} (s : Edge a b) :
    HomotopyCategory.homMk (s.map L) ≫ (Φ.component b).hom =
      (Φ.component a).hom ≫ HomotopyCategory.homMk (s.map R) := by
  have hw := (Φ.arrowIso s).hom.w
  have hl : (Φ.arrowIso s).hom.left = (Φ.component a).hom :=
    congrArg Iso.hom (Φ.arrowIso_left s)
  have hr : (Φ.arrowIso s).hom.right = (Φ.component b).hom :=
    congrArg Iso.hom (Φ.arrowIso_right s)
  exact (congrArg (HomotopyCategory.homMk (s.map L) ≫ ·) hr.symm).trans
    (hw.symm.trans (congrArg (· ≫ HomotopyCategory.homMk (s.map R)) hl))

/-- By contrast, `(arrow_iso_of_areHomotopic mate s).some` factors through the
`Prop`-valued `Nonempty` existential at the single edge `s`, so it is
definitionally independent of the proof `mate : AreHomotopic L R`. -/
theorem arrow_iso_of_areHomotopic_some_indep {D E : SSet.{u}} {L R : D ⟶ E}
    (mate₁ mate₂ : AreHomotopic L R) {a b : D _⦋0⦌} (s : Edge a b) :
    (arrow_iso_of_areHomotopic mate₁ s).some = (arrow_iso_of_areHomotopic mate₂ s).some :=
  rfl

end CoherentMate

section CartesianBoundaryAssembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

omit [Fibration p] in
/-- Fixing `B.comparison = T.edge` for a Cartesian pullback cylinder `(F, Hc, hHc)`
eliminates the boundary-record ambiguity in `strictProductProjectionIsoOf`:
every pair of Cartesian-source records `(T₁, B₁)` and `(T₂, B₂)` for `(F, Hc, hHc)`
determines the exact same projected product isomorphism. -/
theorem strictProductProjectionIsoOf_eq_of_cartesianSource
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (T₁ T₂ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P))
    (B₁ B₂ : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hB₁ : B₁.comparison = T₁.edge) (hB₂ : B₂.comparison = T₂.edge)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (η : HomotopyCategory.mk ((nervePullback p ≫ CX).app _
        (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ typedSlicePullback f F).app _
        (sliceVertex (strictEvaluatedSphere q i))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    strictProductProjectionIsoOf σ p q B₁ CX CY J' hJ' η sphere =
      strictProductProjectionIsoOf σ p q B₂ CX CY J' hJ' η sphere := by
  let : IsIso (HomotopyCategory.homMk B₁.comparison) := B₁.comparison_isIso
  let : IsIso (HomotopyCategory.homMk B₂.comparison) := B₂.comparison_isIso
  have hcomp : HomotopyCategory.homMk B₁.comparison = HomotopyCategory.homMk B₂.comparison := by
    rw [hB₁, hB₂]
    exact OriginalCartesianSourceClass.edge_homMk_eq
      spaces_arrowTarget_isCartesianFibration f F Hc hHc T₁ T₂
  apply Iso.ext
  rw [strictProductProjectionIsoOf_hom, strictProductProjectionIsoOf_hom]
  have hinv : inv (HomotopyCategory.homMk B₁.comparison) =
      inv (HomotopyCategory.homMk B₂.comparison) := by
    apply (cancel_epi (HomotopyCategory.homMk B₁.comparison)).1
    rw [IsIso.hom_inv_id, hcomp, IsIso.hom_inv_id]
  rw [hinv]

omit [Fibration p] in
/-- Fixing `B.comparison = T.edge` for a Cartesian pullback cylinder `(F, Hc, hHc)`
makes `transportMateComponent` canonical and independent of the choice of
Cartesian-source triangle `T` and boundary record `B`. -/
theorem transportMateComponent_eq_of_cartesianSource
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (T₁ T₂ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P))
    (B₁ B₂ : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hB₁ : B₁.comparison = T₁.edge) (hB₂ : B₂.comparison = T₂.edge)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (γ : HomotopyCategory.mk ((Qσ).app _ cσ) ≅
      HomotopyCategory.mk ((Qσ).app _ (overcategoryVertex P.evaluation))) :
    transportMateComponent σ p q i B₁ CX CY J' hJ' sphere γ =
      transportMateComponent σ p q i B₂ CX CY J' hJ' sphere γ := by
  have hcomp : HomotopyCategory.homMk B₁.comparison = HomotopyCategory.homMk B₂.comparison := by
    rw [hB₁, hB₂]
    exact OriginalCartesianSourceClass.edge_homMk_eq
      spaces_arrowTarget_isCartesianFibration f F Hc hHc T₁ T₂
  apply Iso.ext
  simp only [transportMateComponent, Iso.trans_hom, asIso_hom, hcomp]

/-- On any Cartesian-source boundary record `B.comparison = T.edge` of `(F, Hc, hHc)`
with `jointEnd` final, a data-carrying coherent mate
`Φ : CoherentFunctorHomotopy (nervePullback p ≫ CX) (CY ≫ typedSlicePullback f F)`
carries the fixed last-vertex sphere transport via its choice-free component at
`strictEvaluatedSphere q i` if and only if that component equals the canonical
Cartesian `transportMateComponent` (which is invariant across all Cartesian-source
records `(T', B')` of `(F, Hc, hHc)`). -/
theorem coherentMate_hasFixedSphereTransport_iff
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (T : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P))
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hB : B.comparison = T.edge)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (Φ : CoherentFunctorHomotopy (nervePullback p ≫ CX) (CY ≫ typedSlicePullback f F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    let v := sliceVertex (strictEvaluatedSphere q i)
    (∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIsoOf σ p q B CX CY J' hJ' (Φ.component v) sphere).hom ∧
        HasFixedSphereTransport σ p q i J' M.product m s) ↔
      ∃ _hγ : IsIso γ,
        ∀ (T' : OriginalCartesianSourceClass f F Hc
            ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
            ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
            (originalProductCartesianSquare σ P))
          (B' : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)),
          B'.comparison = T'.edge →
          Φ.component v = transportMateComponent σ p q i B' CX CY J' hJ' sphere (asIso γ) := by
  intro γ v
  have hγ : IsIso γ := fixedSphereTransportClass_isIso_of_jointFinal σ p q i J'
    M.product M.product_categorical s hs
  rw [exists_hasFixedSphereTransport_with_class_iff σ p q i J' M.product M.product_categorical s,
    fixedSphereTransportClass_eq_iff_mateComponent σ p q i B CX CY J' hJ' sphere
      M.product M.product_categorical s]
  constructor
  · intro h
    refine ⟨hγ, fun T' B' hB' => h.trans ?_⟩
    exact transportMateComponent_eq_of_cartesianSource σ p q i J' F Hc hHc T T' B B' hB hB'
      CX CY hJ' sphere (asIso γ)
  · rintro ⟨_, h⟩
    exact h T B hB

/-- Specialization of `selectedMate_hasFixedSphereTransport_iff` to a
Cartesian-source boundary record `B.comparison = T.edge` for `(F, Hc, hHc)`:
the required mate component is invariant across all Cartesian-source records
`(T', B')` of `(F, Hc, hHc)`, while the left-hand side compares against the
`Classical.choice`-selected `.some` arrow isomorphism of `mate`. -/
theorem cartesianSource_selectedMate_iff
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (T : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P))
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hB : B.comparison = T.edge)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ typedSlicePullback f F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    (∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ∧
        HasFixedSphereTransport σ p q i J' M.product m s) ↔
      ∃ _hγ : IsIso γ,
        ∀ (T' : OriginalCartesianSourceClass f F Hc
            ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
            ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
            (originalProductCartesianSquare σ P))
          (B' : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)),
          B'.comparison = T'.edge →
          Arrow.leftFunc.mapIso (arrow_iso_of_areHomotopic mate
            (Edge.id (sliceVertex (strictEvaluatedSphere q i)))).some =
          transportMateComponent σ p q i B' CX CY J' hJ' sphere (asIso γ) := by
  intro γ
  have hiff := selectedMate_hasFixedSphereTransport_iff σ p q i J' M s hs B CX CY hJ' mate sphere
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro ⟨hγ, h⟩
    refine ⟨hγ, fun T' B' hB' => h.trans ?_⟩
    exact transportMateComponent_eq_of_cartesianSource σ p q i J' F Hc hHc T T' B B' hB hB'
      CX CY hJ' sphere (asIso γ)
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, h T B hB⟩

set_option maxHeartbeats 2400000 in
/-- End-to-end assembly for the Cartesian-source boundary record of a specified
pullback cylinder `(F, Hc, hHc)`: constructs `(T, B)` with `B.comparison = T.edge`,
determines its canonical mate component `η` uniquely across all Cartesian-source
records of `(F, Hc, hHc)`, realises the literal fixed last-vertex sphere interval,
and reduces `HemisphereIdentityComparison` and the projected `B.boundary` unit
equation solely to the absolute-equator lower restriction equality. -/
theorem exists_cartesianSource_hemisphereIdentityComparison_of_jointFinal
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge))
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation)) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (T : OriginalCartesianSourceClass f F Hc
        ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
        ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare σ P))
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
      (_hB : B.comparison = T.edge)
      (_hγ : IsIso γ)
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T_tgt : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      (∀ (T' : OriginalCartesianSourceClass f F Hc
          ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
          ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
          (originalProductCartesianSquare σ P))
        (B' : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)),
        B'.comparison = T'.edge →
        transportMateComponent σ p q i B' CX CY J' hJ' sphere (asIso γ) = η) ∧
      categoricalEquivalences m.left ∧
      projectedRepresentedClass Qσ m =
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      categoricalEquivalences tAbs.left ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      categoricalEquivalences t.left ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      (projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ tAbs) →
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ t) ≫
            HomotopyCategory.homMk (υ.unit.map Qσ) =
          projectedRepresentedClass Qσ M.product ≫
            eqToHom (congrArg HomotopyCategory.mk
              (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
            η.hom ≫ (mapHomotopyCategory (typedSlicePullback f F)).map sphere.hom ≫
            HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback f F)) ≫
            HomotopyCategory.homMk B.boundary ∧
        ∃ (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
          L ≫ (fatHemisphereTargetInSlice eσ i).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L =
            (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
          stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T_tgt).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m))) := by
  intro γ
  obtain ⟨T, B, hB⟩ := exists_originalTriangleBoundary_with_cartesianSource σ P
    spaces_arrowTarget_isCartesianFibration F Hc hHc hθ
  obtain ⟨hγ, m, _, _, S, T_tgt, tAbs, t, hmCat, hmClass, hms, _, hKSs, _, _,
      hAbs, htAbs, htCat, htNat, _, hImp⟩ :=
    exists_originalHemisphereIdentityComparison_of_jointFinal σ p q i J' M s hs υ B
      CX CY hJ' sphere equator
  refine ⟨T, B, hB, hγ, m, S, T_tgt, tAbs, t, ?_, hmCat, hmClass, hms, hKSs,
    hAbs, htAbs, htCat, htNat, ?_⟩
  · intro T' B' hB'
    exact transportMateComponent_eq_of_cartesianSource σ p q i J' F Hc hHc T' T B' B hB' hB
      CX CY hJ' sphere (asIso γ)
  · intro hLower
    obtain ⟨_, hUnit, L, W, hL, hL₁, hL₀, hWs, _⟩ := hImp hLower
    exact ⟨hUnit, L, W, hL, hL₁, hL₀, hWs⟩

end CartesianBoundaryAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
