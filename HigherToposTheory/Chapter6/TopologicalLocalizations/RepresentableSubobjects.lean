module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits

import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.ClassifyingObjects
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.YonedaPathComponents

/-!
# Subobjects of representable presheaves and sieves

Formalization of [HTT Proposition 6.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed p. 579): for every small ∞-category `C` and vertex `c : C _⦋0⦌`,
equivalence classes of monomorphisms `u : U ⟶ j(c)` in `presheaves C` are in order-preserving
bijection with sieves on `c` (`ObjectSieve c`), compatible with pullbacks along edges of `C`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Homotopy-category Yoneda functor and sieves of arrows into `j(c)` -/

/-- Lift a simplicial set's homotopy category along `SSet.uliftFunctor`. -/
@[expose] def uliftHomotopyCategoryFunctor (C : SSet.{u}) :
    C.HomotopyCategory ⥤ (SSet.uliftFunctor.{u + 1, u}.obj C).HomotopyCategory :=
  let UC := SSet.uliftFunctor.{u + 1, u}.obj C
  CategoryTheory.Quotient.lift _
    (Cat.FreeRefl.lift
      { obj := fun x : SSet.OneTruncation₂ ((truncation 2).obj C) ↦
          HomotopyCategory.mk (X := UC) (ULift.up x)
        map := fun {x y} e ↦ homMk (X := UC) (Edge.mk (X := UC) (ULift.up e.edge)
          (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
        map_id := fun x ↦ by
          change homMk (X := UC) (Edge.id (X := UC) (ULift.up x)) = 𝟙 _
          exact SSet.HomotopyCategory.homMk_id (X := UC) (ULift.up x) })
    (by
      rintro _ _ _ _ ⟨h⟩
      change homMk (X := UC) _ ≫ homMk (X := UC) _ = homMk (X := UC) _
      exact SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (X := UC) (ULift.up h.simplex)
          (congrArg ULift.up h.d₂) (congrArg ULift.up h.d₀) (congrArg ULift.up h.d₁)))

/-- Inverse of `uliftHomotopyCategoryFunctor`. -/
@[expose] def uliftHomotopyFunctorInv (C : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}.obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
  let UC := SSet.uliftFunctor.{u + 1, u}.obj C
  CategoryTheory.Quotient.lift _
    (Cat.FreeRefl.lift
      { obj := fun x : SSet.OneTruncation₂ ((truncation 2).obj UC) ↦
          HomotopyCategory.mk (X := C) x.down
        map := fun {x y} e ↦ homMk (X := C) (Edge.mk (X := C) e.edge.down
          (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
        map_id := fun x ↦ by
          change homMk (X := C) (Edge.id (X := C) x.down) = 𝟙 _
          exact SSet.HomotopyCategory.homMk_id (X := C) x.down })
    (by
      rintro _ _ _ _ ⟨h⟩
      change homMk (X := C) _ ≫ homMk (X := C) _ = homMk (X := C) _
      exact SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (X := C) h.simplex.down
          (congrArg ULift.down h.d₂) (congrArg ULift.down h.d₀) (congrArg ULift.down h.d₁)))

@[simp]
theorem uliftHomotopyCategoryFunctor_obj_mk {C : SSet.{u}} (x : C _⦋0⦌) :
    (uliftHomotopyCategoryFunctor C).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (ULift.up x) :=
  rfl

@[simp]
theorem uliftHomotopyCategoryFunctor_map_homMk {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    (uliftHomotopyCategoryFunctor C).map (homMk e) =
      homMk (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)) :=
  rfl

/-- `uliftHomotopyCategoryFunctor` is an equivalence of categories. -/
def uliftHomotopyEquiv (C : SSet.{u}) :
    C.HomotopyCategory ≌ (SSet.uliftFunctor.{u + 1, u}.obj C).HomotopyCategory where
  functor := uliftHomotopyCategoryFunctor C
  inverse := uliftHomotopyFunctorInv C
  unitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    induction x using HomotopyCategory.rec with | mk v => rfl)) (fun {x y} f ↦ by
      induction f using HomotopyCategory.hom_rec with
      | homMk e =>
        change homMk e ≫ 𝟙 _ = 𝟙 _ ≫ homMk (Edge.mk e.edge e.src_eq e.tgt_eq)
        rw [Category.comp_id, Category.id_comp]
        rfl
      | comp g h ih₁ ih₂ =>
        simp only [Functor.id_obj, Functor.comp_obj, eqToIso.hom, Functor.id_map, Functor.comp_map,
          Functor.map_comp] at ih₁ ih₂ ⊢
        rw [Category.assoc, ih₂, ← Category.assoc, ih₁, Category.assoc])
  counitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    induction x using HomotopyCategory.rec with | mk v => rfl)) (fun {x y} f ↦ by
      induction f using HomotopyCategory.hom_rec with
      | homMk e =>
        change homMk (Edge.mk e.edge e.src_eq e.tgt_eq) ≫ 𝟙 _ = 𝟙 _ ≫ homMk e
        rw [Category.comp_id, Category.id_comp]
        rfl
      | comp g h ih₁ ih₂ =>
        simp only [Functor.id_obj, Functor.comp_obj, eqToIso.hom, Functor.id_map, Functor.comp_map,
          Functor.map_comp] at ih₁ ih₂ ⊢
        rw [Category.assoc, ih₂, ← Category.assoc, ih₁, Category.assoc])

/-- The Yoneda functor on homotopy categories `hC ⥤ h(P(C))`. -/
@[expose] def printedYonedaHomotopyFunctor (C : SSet.{u}) :
    C.HomotopyCategory ⥤ (presheaves C).HomotopyCategory :=
  uliftHomotopyCategoryFunctor C ⋙ mapHomotopyCategory (printedYonedaEmbedding C)

@[simp]
theorem printedYonedaHomotopyFunctor_obj_mk {C : SSet.{u}} (x : C _⦋0⦌) :
    (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (printedYonedaVertex x) :=
  rfl

/-- The Yoneda functor on homotopy categories is fully faithful. -/
theorem printedYonedaHomotopyFunctor_fullyFaithful (C : SSet.{u}) :
    Nonempty (printedYonedaHomotopyFunctor C).FullyFaithful := by
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful C).ordinary
  exact ⟨(uliftHomotopyEquiv C).fullyFaithfulFunctor.comp ff⟩

/-- The Yoneda edge `j(f) : Δ[1] ⟶ presheaves C` associated to an edge `f : Δ[1] ⟶ C`. -/
@[expose] def printedYonedaEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding C

theorem printedYonedaEdge_source {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeSource (printedYonedaEdge f) = printedYonedaVertex (edgeSource f) :=
  rfl

theorem printedYonedaEdge_target {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    edgeTarget (printedYonedaEdge f) = printedYonedaVertex (edgeTarget f) :=
  rfl

theorem printedYonedaHomotopyFunctor_map_edgeOfMap {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (printedYonedaHomotopyFunctor C).map (homMk (edgeOfMap f)) =
      homMk (edgeOfMap (printedYonedaEdge f)) := by
  dsimp only [printedYonedaHomotopyFunctor, Functor.comp_map]
  rw [uliftHomotopyCategoryFunctor_map_homMk, SSet.mapHomotopyCategory_map_homMk]
  congr 1

/-- The sieve on `HomotopyCategory.mk c` in `hC` consisting of those morphisms `f : d ⟶ c`
whose Yoneda image `j(f) : j(d) ⟶ j(c)` factors through `u : U ⟶ j(c)`. -/
@[expose] def homotopySieveOfArrow {C : SSet.{u}} {c : C _⦋0⦌}
    (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (hu : edgeTarget u = printedYonedaVertex c) :
    Sieve (HomotopyCategory.mk c) where
  arrows x f :=
    ∃ g : (printedYonedaHomotopyFunctor C).obj x ⟶ HomotopyCategory.mk (edgeSource u),
      g ≫ homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu) =
        (printedYonedaHomotopyFunctor C).map f
  downward_closed := by
    rintro x y f ⟨g, hg⟩ h
    refine ⟨(printedYonedaHomotopyFunctor C).map h ≫ g, ?_⟩
    rw [Category.assoc, hg, Functor.map_comp]

/-- The `ObjectSieve c` associated to an arrow `u : U ⟶ j(c)` in `presheaves C`
(HTT §6.2.2, p. 579). -/
@[expose] def sieveOfArrow {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (hu : edgeTarget u = printedYonedaVertex c) :
    ObjectSieve c :=
  sieveEquivObjectSieve c (homotopySieveOfArrow u hu)

theorem mem_homotopySieveOfArrow_iff_π₀ {C : SSet.{u}} {c : C _⦋0⦌}
    (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (hu : edgeTarget u = printedYonedaVertex c)
    (d : C _⦋0⦌) (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
        presheaves C ⟶ spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d))) :
    homotopySieveOfArrow u hu f ↔
      ∃ x : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
          presheaves C ⟶ spaces.{u}) ⋙ spacesπ₀).obj (HomotopyCategory.mk (edgeSource u)),
        (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex d)
          spaces.{u} : presheaves C ⟶ spaces.{u}) ⋙ spacesπ₀).map
          (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) x =
          Y.homEquiv ((printedYonedaHomotopyFunctor C).map f) := by
  let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  let k : HomotopyCategory.mk (edgeSource u) ⟶
      (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk c) :=
    homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Y.homEquiv g, ?_⟩
    exact (Y.homEquiv_comp k g).symm.trans (congrArg Y.homEquiv hg)
  · rintro ⟨x, hx⟩
    refine ⟨Y.homEquiv.symm x, Y.homEquiv.injective ?_⟩
    exact (Y.homEquiv_comp k (Y.homEquiv.symm x)).trans
      ((congrArg ((mapHomotopyCategory ev ⋙ spacesπ₀).map k) (Y.homEquiv.apply_symm_apply x)).trans hx)

/-! ### Section 2: Uniqueness, order comparison, and pullback compatibility -/

private theorem edgeOfMap_eq_cast {X : SSet.{u}} {a' b' : X _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (ha : edgeSource f = a') (hb : edgeTarget f = b')
    (e : X.Edge a' b') (he : e.edge = SSet.yonedaEquiv f) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk (edgeOfMap f) ≫
      eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  congr 1
  exact Edge.ext he

/-- Pullback compatibility of `homotopySieveOfArrow` along Yoneda images of edges of `C`. -/
theorem homotopySieveOfArrow_pullback {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    {u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hu : edgeTarget u = printedYonedaVertex (edgeTarget f))
    {u' : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hu' : edgeTarget u' = printedYonedaVertex (edgeSource f))
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C} (hs : IsPullbackSquare s)
    (hLeft : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s = u')
    (hRight : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s = u)
    (hBot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s = printedYonedaEdge f) :
    homotopySieveOfArrow u' hu' =
      (homotopySieveOfArrow u hu).pullback (homMk (edgeOfMap f)) := by
  let t := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s
  have hx_eq : edgeSource t = edgeSource u' := by
    dsimp only [t, edgeSource]; rw [← hLeft]
    change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
  have hb_eq : edgeTarget t = edgeSource u := by
    dsimp only [t, edgeTarget, edgeSource]; rw [← hRight]
    change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
  let ea : Edge (edgeSource u') (printedYonedaVertex (edgeSource f)) :=
    Edge.mk (SSet.yonedaEquiv u') (edge_δ_one u') ((edge_δ_zero u').trans hu')
  let eb : Edge (edgeSource u') (edgeSource u) :=
    Edge.mk (SSet.yonedaEquiv t) ((edge_δ_one t).trans hx_eq) ((edge_δ_zero t).trans hb_eq)
  let eac : Edge (printedYonedaVertex (edgeSource f)) (printedYonedaVertex (edgeTarget f)) :=
    edgeOfMap (printedYonedaEdge f)
  let ebc : Edge (edgeSource u) (printedYonedaVertex (edgeTarget f)) :=
    Edge.mk (SSet.yonedaEquiv u) (edge_δ_one u) ((edge_δ_zero u).trans hu)
  have hxa : SSet.yonedaEquiv.symm ea.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s := by
    rw [hLeft]; exact SSet.yonedaEquiv.symm_apply_apply u'
  have hxb : SSet.yonedaEquiv.symm eb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s :=
    SSet.yonedaEquiv.symm_apply_apply t
  have hac : SSet.yonedaEquiv.symm eac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s := by
    rw [hBot]; exact SSet.yonedaEquiv.symm_apply_apply (printedYonedaEdge f)
  have hbc : SSet.yonedaEquiv.symm ebc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s := by
    rw [hRight]; exact SSet.yonedaEquiv.symm_apply_apply u
  have hcomm : homMk ea ≫ homMk eac = homMk eb ≫ homMk ebc :=
    homMk_comp_eq_of_square hxa hxb hac hbc
  have hea_eq : homMk ea = homMk (edgeOfMap u') ≫ eqToHom (congrArg HomotopyCategory.mk hu') := by
    simpa only [eqToHom_refl, Category.id_comp] using edgeOfMap_eq_cast u' rfl hu' ea rfl
  have hebc_eq : homMk ebc = homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu) := by
    simpa only [eqToHom_refl, Category.id_comp] using edgeOfMap_eq_cast u rfl hu ebc rfl
  ext x g
  change homotopySieveOfArrow u' hu' g ↔ homotopySieveOfArrow u hu (g ≫ homMk (edgeOfMap f))
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ≫ homMk eb, ?_⟩
    rw [Category.assoc, ← hebc_eq, ← hcomm, ← Category.assoc, hea_eq, ha,
      Functor.map_comp, printedYonedaHomotopyFunctor_map_edgeOfMap]
  · rintro ⟨b, hb⟩
    have hcompat : (printedYonedaHomotopyFunctor C).map g ≫ homMk eac = b ≫ homMk ebc := by
      rw [hebc_eq, hb, Functor.map_comp, printedYonedaHomotopyFunctor_map_edgeOfMap]
    obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨a, ha₁, _⟩ := hs.exists_hom (w := printedYonedaVertex w) hxa hxb hac hbc
      ((printedYonedaHomotopyFunctor C).map g) b hcompat
    exact ⟨a, (congrArg (a ≫ ·) hea_eq.symm).trans ha₁⟩

/-- Pullback compatibility of `sieveOfArrow` along edges of `C`. -/
theorem sieveOfArrow_pullback {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    {u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hu : edgeTarget u = printedYonedaVertex (edgeTarget f))
    {u' : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hu' : edgeTarget u' = printedYonedaVertex (edgeSource f))
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C} (hs : IsPullbackSquare s)
    (hLeft : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s = u')
    (hRight : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s = u)
    (hBot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s = printedYonedaEdge f) :
    sieveOfArrow u' hu' = (sieveOfArrow u hu).pullback f := by
  unfold sieveOfArrow
  rw [homotopySieveOfArrow_pullback f hu hu' hs hLeft hRight hBot]
  exact sieveEquivObjectSieve_pullback f (homotopySieveOfArrow u hu)

/-- For monomorphisms `u₁, u₂` into `j(c)` in `presheaves C`, if `sieveOfArrow u₁ ≤ sieveOfArrow u₂`,
then the first projection `p₁ : U₁ ×_{j(c)} U₂ ⟶ U₁` in any pullback square is an equivalence. -/
theorem isEquivalenceEdge_pullback_left_of_sieve_le {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {u₁ u₂ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hu₁ : edgeTarget u₁ = printedYonedaVertex c) (hu₂ : edgeTarget u₂ = printedYonedaVertex c)
    (hm₂ : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv u₂)))
    (hle : homotopySieveOfArrow u₁ hu₁ ≤ homotopySieveOfArrow u₂ hu₂)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C} (hs : IsPullbackSquare s)
    (hBot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s = u₁)
    (hRight : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s = u₂) :
    IsEquivalenceEdge (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s) := by
  let p₁ := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s
  have hm₁ : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv p₁)) := by
    have hpb := isPullbackStableArrowClass_monomorphismArrows (presheaves C)
    have hlim : IsLimitDiagram (arrowCoherentSquare (curry s)) := by
      rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
        isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
      exact hs
    have h0 : arrowVertexEquiv (presheaves C) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry s)) = u₂ := by
      rw [arrowVertexEquiv_δ_comp, ← hRight]
      simp only [stdSimplex.δ_zero_eq_const, SSet.comp_const, uncurry_curry]
    have h1 : arrowVertexEquiv (presheaves C) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry s)) = p₁ := by
      rw [arrowVertexEquiv_δ_comp]
      simp only [p₁, stdSimplex.δ_one_eq_const, SSet.comp_const, uncurry_curry]
    have hmem := hpb (curry s) hlim (h0.symm ▸ hm₂)
    exact h1 ▸ hmem
  apply (isEquivalenceEdge_iff_pointwise p₁).2
  intro v
  obtain ⟨d, rfl⟩ : ∃ d : C _⦋0⦌, v = printedYonedaEvaluationVertex d :=
    ⟨opObjEquiv v.down, by cases v with | up w => exact congrArg ULift.up (opObjEquiv.symm_apply_apply w).symm⟩
  let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  have hm_ev : IsTruncatedKanMap (-1) (spacesHom (Edge.mk' (SSet.yonedaEquiv (p₁ ≫ ev)))).hom := by
    rw [← isTruncatedMorphism_spaces_iff]
    exact (isMonomorphism_presheaves_iff_eval p₁).1 hm₁ (printedYonedaEvaluationVertex d)
  have hsurj : Function.Surjective (mapπ₀ (spacesHom (Edge.mk' (SSet.yonedaEquiv (p₁ ≫ ev)))).hom) := by
    intro y
    obtain ⟨Y₀⟩ := nonempty_corepresentableBy_printedYonedaVertex d
    let Y : (mapHomotopyCategory ev ⋙ spacesπ₀).CorepresentableBy
        ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d)) := Y₀
    obtain ⟨ff⟩ := printedYonedaHomotopyFunctor_fullyFaithful C
    have hsrc_p₁ : spaces.{u}.δ 0 (SSet.yonedaEquiv (p₁ ≫ ev)) = ev.app (op ⦋0⦌) (edgeSource u₁) := by
      rw [edge_δ_zero]
      have : edgeTarget p₁ = edgeSource u₁ := by
        dsimp only [p₁, edgeTarget, edgeSource]
        rw [← hBot]
        change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _)
        congr 1
      exact congrArg (ev.app (op ⦋0⦌)) this
    let y₀ : (mapHomotopyCategory ev ⋙ spacesπ₀).obj (HomotopyCategory.mk (edgeSource u₁)) :=
      cast (congrArg (fun w ↦ π₀ (spaces.vertexEquiv w).obj) hsrc_p₁) y
    let g₁ : (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d) ⟶
        HomotopyCategory.mk (edgeSource u₁) := Y.homEquiv.symm y₀
    let k₁ : HomotopyCategory.mk (edgeSource u₁) ⟶
        (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk c) :=
      homMk (edgeOfMap u₁) ≫ eqToHom (congrArg HomotopyCategory.mk hu₁)
    let h_to_c : (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d) ⟶
        (printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk c) :=
      g₁ ≫ k₁
    obtain ⟨f, hf⟩ := ff.map_surjective (X := HomotopyCategory.mk d) (Y := HomotopyCategory.mk c) h_to_c
    have hf₁ : homotopySieveOfArrow u₁ hu₁ f := ⟨g₁, hf.symm⟩
    have hf₂ : homotopySieveOfArrow u₂ hu₂ f := hle _ hf₁
    obtain ⟨z, hz⟩ := (mem_homotopySieveOfArrow_iff_π₀ u₂ hu₂ d f Y).1 hf₂
    have hy_eq : (mapHomotopyCategory ev ⋙ spacesπ₀).map k₁ y₀ =
        (mapHomotopyCategory ev ⋙ spacesπ₀).map
          (homMk (edgeOfMap u₂) ≫ eqToHom (congrArg HomotopyCategory.mk hu₂)) z := by
      have h1 : (mapHomotopyCategory ev ⋙ spacesπ₀).map k₁ y₀ =
          Y.homEquiv ((printedYonedaHomotopyFunctor C).map f) := by
        have hcomp := Y.homEquiv_comp k₁ g₁
        have happ : Y.homEquiv g₁ = y₀ := Y.homEquiv.apply_symm_apply y₀
        exact ((congrArg ((mapHomotopyCategory ev ⋙ spacesπ₀).map k₁) happ.symm).trans
          hcomp.symm).trans (congrArg Y.homEquiv hf.symm)
      exact h1.trans hz.symm
    have hs_ev : IsPullbackSquare (s ≫ ev) := by
      change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ s ≫ ev)
      rw [← Category.assoc]
      exact evalAtVertex_preservesPullbacks _ hs
    let top := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s
    have hCorner00 : edgeSource p₁ = edgeSource top := by
      dsimp only [p₁, top, edgeSource]; change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
    have hCorner10 : edgeTarget p₁ = edgeSource u₁ := by
      dsimp only [p₁, edgeTarget, edgeSource]; rw [← hBot]
      change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
    have hCorner01 : edgeTarget top = edgeSource u₂ := by
      dsimp only [top, edgeTarget, edgeSource]; rw [← hRight]
      change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
    let exa : Edge (ev.app (op ⦋0⦌) (edgeSource p₁)) (ev.app (op ⦋0⦌) (edgeSource u₁)) :=
      Edge.mk (SSet.yonedaEquiv (p₁ ≫ ev)) (edge_δ_one (p₁ ≫ ev))
        ((edge_δ_zero (p₁ ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hCorner10))
    let exb : Edge (ev.app (op ⦋0⦌) (edgeSource p₁)) (ev.app (op ⦋0⦌) (edgeSource u₂)) :=
      Edge.mk (SSet.yonedaEquiv (top ≫ ev))
        ((edge_δ_one (top ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hCorner00.symm))
        ((edge_δ_zero (top ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hCorner01))
    let eac : Edge (ev.app (op ⦋0⦌) (edgeSource u₁)) (ev.app (op ⦋0⦌) (printedYonedaVertex c)) :=
      Edge.mk (SSet.yonedaEquiv (u₁ ≫ ev)) (edge_δ_one (u₁ ≫ ev))
        ((edge_δ_zero (u₁ ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hu₁))
    let ebc : Edge (ev.app (op ⦋0⦌) (edgeSource u₂)) (ev.app (op ⦋0⦌) (printedYonedaVertex c)) :=
      Edge.mk (SSet.yonedaEquiv (u₂ ≫ ev)) (edge_δ_one (u₂ ≫ ev))
        ((edge_δ_zero (u₂ ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hu₂))
    have hxa : SSet.yonedaEquiv.symm exa.edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (s ≫ ev) := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (p₁ ≫ ev)) = _
      rw [SSet.yonedaEquiv.symm_apply_apply, Category.assoc]
    have hxb : SSet.yonedaEquiv.symm exb.edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (s ≫ ev) := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (top ≫ ev)) = _
      rw [SSet.yonedaEquiv.symm_apply_apply, Category.assoc]
    have hac : SSet.yonedaEquiv.symm eac.edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (s ≫ ev) := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (u₁ ≫ ev)) = _
      rw [SSet.yonedaEquiv.symm_apply_apply, ← hBot, Category.assoc]
    have hbc : SSet.yonedaEquiv.symm ebc.edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ (s ≫ ev) := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (u₂ ≫ ev)) = _
      rw [SSet.yonedaEquiv.symm_apply_apply, ← hRight, Category.assoc]
    have hEdge (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (hu : edgeTarget u = printedYonedaVertex c)
        (e : Edge (ev.app (op ⦋0⦌) (edgeSource u)) (ev.app (op ⦋0⦌) (printedYonedaVertex c)))
        (he : e.edge = SSet.yonedaEquiv (u ≫ ev))
        (w : (mapHomotopyCategory ev ⋙ spacesπ₀).obj (HomotopyCategory.mk (edgeSource u))) :
        mapπ₀ (spacesHom e).hom w =
          (mapHomotopyCategory ev ⋙ spacesπ₀).map
            (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) w := by
      have hm : (mapHomotopyCategory ev).map
          (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) = homMk e := by
        rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk]
        have he' : ((edgeOfMap u).map ev).edge = e.edge := by
          rw [he]; exact (SSet.yonedaEquiv_comp u ev).symm
        have hgen : ∀ {x y y' : presheaves C _⦋0⦌} (h : y = y')
            (a : Edge (ev.app (op ⦋0⦌) x) (ev.app (op ⦋0⦌) y))
            (b : Edge (ev.app (op ⦋0⦌) x) (ev.app (op ⦋0⦌) y')),
            a.edge = b.edge →
            homMk a ≫ (mapHomotopyCategory ev).map (eqToHom (congrArg HomotopyCategory.mk h)) = homMk b := by
          rintro x y _ rfl a b hab
          have : a = b := Edge.ext hab
          subst this
          simp
        exact hgen hu ((edgeOfMap u).map ev) e he'
      exact (spacesπ₀_map_homMk e w).symm.trans (congrArg (fun g ↦ spacesπ₀.map g w) hm.symm)
    have hmatch : mapπ₀ (spacesHom eac).hom y₀ = mapπ₀ (spacesHom ebc).hom z :=
      (hEdge u₁ hu₁ eac rfl y₀).trans (hy_eq.trans (hEdge u₂ hu₂ ebc rfl z).symm)
    obtain ⟨m, hm₁, _⟩ := hs_ev.exists_π₀_spaces hxa hxb hac hbc y₀ z hmatch
    have hm_eq : ∀ {a₁ b₁ a₂ b₂ : spaces.{u} _⦋0⦌} (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂)
        (ha : a₁ = a₂) (hb : b₁ = b₂) (he : e₁.edge = e₂.edge)
        (m : π₀ (spaces.vertexEquiv a₂).obj) (y : π₀ (spaces.vertexEquiv b₁).obj),
        mapπ₀ (spacesHom e₂).hom m = cast (congrArg (fun w ↦ π₀ (spaces.vertexEquiv w).obj) hb) y →
        mapπ₀ (spacesHom e₁).hom (cast (congrArg (fun w ↦ π₀ (spaces.vertexEquiv w).obj) ha.symm) m) = y := by
      rintro a₁ b₁ _ _ e₁ e₂ rfl rfl he m y hm
      have : e₁ = e₂ := Edge.ext he
      subst this
      exact hm
    exact ⟨cast (congrArg (fun w ↦ π₀ (spaces.vertexEquiv w).obj) (edge_δ_one (p₁ ≫ ev)).symm) m,
      hm_eq (Edge.mk' (SSet.yonedaEquiv (p₁ ≫ ev))) exa (edge_δ_one (p₁ ≫ ev)) hsrc_p₁ rfl m y hm₁⟩
  have hneg2 : IsTruncatedKanMap (-2) (spacesHom (Edge.mk' (SSet.yonedaEquiv (p₁ ≫ ev)))).hom :=
    isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀ hm_ev hsurj
  rw [IsEquivalenceEdge, ← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_spaces_iff]
  exact hneg2

end

end HigherToposTheory
