module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.RepresentableSubobjects

import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.YonedaPathComponents
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Construction of sieve monomorphisms and HTT Proposition 6.2.2.5

For a small ∞-category `C`, vertex `c : C _⦋0⦌`, and sieve `R : ObjectSieve c`, we construct
an explicit monomorphism `monoOfSieve R : Δ[1] ⟶ presheaves C` with target `printedYonedaVertex c`
whose associated sieve is `R`. Combined with `RepresentableSubobjects.lean`, this establishes
[HTT Proposition 6.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed p. 579): the bijection `Sub(j(c)) ≃ ObjectSieve c`.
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

private local instance (priority := 2000) instSieveMonoEnrichedSSet : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev UL := SSet.uliftFunctor.{u + 1, u}
private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u}
private abbrev R_coh := coherentRealization.{u}
private abbrev I₂Cat : Cat.{u, u} := Cat.of (ULift.{u} (Fin 2))
private abbrev I₂ : SmallSimplicialCategory.{u} := discreteSimplicialCategory I₂Cat

private def intervalToI₂Nerve : (Δ[1] : SSet.{u}) ⟶ N.obj I₂ :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    (discreteSimplicialNerveIso (ULift.{u} (Fin 2))).hom

private def intervalToI₂Realization : R_coh.obj (Δ[1] : SSet.{u}) ⟶ I₂ :=
  (coherentRealizationAdjunction.homEquiv (Δ[1] : SSet.{u}) I₂).symm intervalToI₂Nerve

/-! ### Section 1: Transporting sieves from `hC` to `ComponentCategory (realizationSingularCategory C)` -/

/-- The canonical functor `hC ⥤ ComponentCategory (realizationSingularCategory C)`. -/
private def rsComponentFunctor (C : SSet.{u}) :
    C.HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u} (realizationSingularCategory C) :=
  (show C.HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u} (R_coh.obj C) from
    (coherentRealizationComponentsIso.inv.app C).toFunctor) ⋙
    SimplicialComponents.componentFunctor
      (show R_coh.obj C ⟶ realizationSingularCategory C from
        cgEnrichmentAdjunction.unit.app (R_coh.obj C))

private theorem rsComponentFunctor_fullyFaithful (C : SSet.{u}) :
    Nonempty (rsComponentFunctor C).FullyFaithful := by
  have h1 : Nonempty ((show C.HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u} (R_coh.obj C) from
      (coherentRealizationComponentsIso.inv.app C).toFunctor)).FullyFaithful :=
    ⟨(Cat.equivOfIso (coherentRealizationComponentsIso.app C).symm).fullyFaithfulFunctor⟩
  let uRS : R_coh.obj C ⟶ realizationSingularCategory C := cgEnrichmentAdjunction.unit.app (R_coh.obj C)
  have h2 : Nonempty (SimplicialComponents.componentFunctor uRS).FullyFaithful := by
    rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
    intro x y
    have hgeo : simplicialGeometricWeakEquivalences (uRS.map x y) :=
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (uRS.map x y)).2
        ((SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory uRS).1
          ((SimplicialFunctor.isGeometricEquivalence_iff uRS).1
            (cgEnrichmentUnit_isGeometricEquivalence (R_coh.obj C))).1 x y))
    have hbij : Function.Bijective (mapπ₀ (uRS.map x y)) :=
      bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _
        (Localization.inverts simplicialGeometricWeakEquivalences.Q
          simplicialGeometricWeakEquivalences (uRS.map x y) hgeo)
    have heq : (SimplicialComponents.componentFunctor uRS).map (X := x) (Y := y) =
        (SimplicialComponents.homEquiv (C := realizationSingularCategory C) (uRS.obj x) (uRS.obj y)).symm ∘
          mapπ₀ (uRS.map x y) ∘
          (SimplicialComponents.homEquiv (C := R_coh.obj C) x y) := by
      funext f
      obtain ⟨g, rfl⟩ := SimplicialComponents.homMk_surjective (C := R_coh.obj C) x y f
      rfl
    rw [heq]
    exact (SimplicialComponents.homEquiv (C := realizationSingularCategory C) _ _).symm.bijective.comp
      (hbij.comp (SimplicialComponents.homEquiv (C := R_coh.obj C) x y).bijective)
  exact h1.elim fun f1 ↦ h2.map fun f2 ↦ f1.comp f2

private theorem rsComponentFunctor_obj_mk (C : SSet.{u}) (x : C _⦋0⦌) :
    (rsComponentFunctor C).obj (HomotopyCategory.mk x) =
      SimplicialComponents.of (printedYonedaObject x) := by
  let F : C.HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u} (R_coh.obj C) :=
    (coherentRealizationComponentsIso.inv.app C).toFunctor
  change (SimplicialComponents.componentFunctor
      (show R_coh.obj C ⟶ realizationSingularCategory C from
        cgEnrichmentAdjunction.unit.app (R_coh.obj C))).obj
      (F.obj (HomotopyCategory.mk x)) = _
  have h : F.obj (HomotopyCategory.mk x) =
      SimplicialComponents.of (C := R_coh.obj C) (printedYonedaObject x) := by
    have hv := coherentRealizationComponentsIso_vertex x
    have hinv := congrArg F.obj hv
    have hcomp := Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (coherentRealizationComponentsIso.hom_inv_id_app C))
      (SimplicialComponents.of.{u, u} (C := R_coh.obj C) (printedYonedaObject x))
    exact hinv.symm.trans hcomp
  rw [h]
  rfl

private theorem rsComponentFunctor_essSurj (C : SSet.{u}) :
    (rsComponentFunctor C).EssSurj := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := coherentRealization_vertex_surjective C y
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
  rw [rsComponentFunctor_obj_mk]
  exact congrArg SimplicialComponents.of hx

private theorem rsComponentFunctor_isEquivalence (C : SSet.{u}) :
    (rsComponentFunctor C).IsEquivalence := by
  obtain ⟨ff⟩ := rsComponentFunctor_fullyFaithful C
  have := rsComponentFunctor_essSurj C
  exact ⟨ff.faithful, ff.full, this⟩

private def rsComponentEquiv (C : SSet.{u}) :
    C.HomotopyCategory ≌ SimplicialComponents.ComponentCategory.{u} (realizationSingularCategory C) :=
  letI := rsComponentFunctor_isEquivalence C
  (rsComponentFunctor C).asEquivalence

/-- Transport a sieve `S` on `HomotopyCategory.mk c` to a sieve on `of (printedYonedaObject c)`
in `ComponentCategory (realizationSingularCategory C)`. -/
private def sieveInRS {C : SSet.{u}} {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    Sieve (SimplicialComponents.of (printedYonedaObject c)) where
  arrows y g :=
    ∃ (x : C.HomotopyCategory) (f : x ⟶ HomotopyCategory.mk c),
      S.arrows f ∧ ∃ e : y ≅ (rsComponentFunctor C).obj x,
        g = e.hom ≫ (rsComponentFunctor C).map f ≫ eqToHom (rsComponentFunctor_obj_mk C c)
  downward_closed := by
    rintro y z g ⟨x, f, hf, e, rfl⟩ h
    obtain ⟨w, ⟨ew⟩⟩ := (rsComponentFunctor_essSurj C).mem_essImage z
    obtain ⟨ff⟩ := rsComponentFunctor_fullyFaithful C
    obtain ⟨k, hk⟩ := ff.map_surjective (ew.hom ≫ h ≫ e.hom)
    refine ⟨w, k ≫ f, S.downward_closed hf k, ew.symm, ?_⟩
    rw [Functor.map_comp, hk]
    simp [Category.assoc]

private theorem mem_sieveInRS_iff {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (d : C _⦋0⦌) (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) :
    (sieveInRS S).arrows (eqToHom (rsComponentFunctor_obj_mk C d).symm ≫
      (rsComponentFunctor C).map f ≫ eqToHom (rsComponentFunctor_obj_mk C c)) ↔ S.arrows f := by
  constructor
  · rintro ⟨x, f', hf', e, he⟩
    obtain ⟨ff⟩ := rsComponentFunctor_fullyFaithful C
    let e' : (rsComponentFunctor C).obj (HomotopyCategory.mk d) ⟶ (rsComponentFunctor C).obj x :=
      eqToHom (rsComponentFunctor_obj_mk C d) ≫ e.hom
    obtain ⟨k, hk⟩ := ff.map_surjective e'
    have hfk : f = k ≫ f' := ff.map_injective (by
      rw [Functor.map_comp, hk]
      have h1 := congrArg (fun m ↦ eqToHom (rsComponentFunctor_obj_mk C d) ≫ m ≫
        eqToHom (rsComponentFunctor_obj_mk C c).symm) he
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp, eqToHom_trans_assoc, e'] using h1)
    rw [hfk]
    exact S.downward_closed hf' k
  · intro hf
    exact ⟨HomotopyCategory.mk d, f, hf, eqToIso (rsComponentFunctor_obj_mk C d).symm, rfl⟩

/-- The set of connected components of `x ⟶[SSet] printedYonedaObject c` belonging to `S`. -/
private def sieveComponentSet {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (x : realizationSingularCategory C) :
    Set (π₀ (x ⟶[SSet.{u}] printedYonedaObject c)) :=
  { p | (sieveInRS S).arrows ((SimplicialComponents.homEquiv x (printedYonedaObject c)).symm p) }

private theorem sieveComponentSet_closed {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) {x y : realizationSingularCategory C}
    (g : (y ⟶[SSet.{u}] x) _⦋0⦌) (f : (x ⟶[SSet.{u}] printedYonedaObject c) _⦋0⦌)
    (hf : π₀.mk f ∈ sieveComponentSet S x) :
    π₀.mk ((eComp SSet.{u} y x (printedYonedaObject c)).app (op ⦋0⦌) (g, f)) ∈
      sieveComponentSet S y := by
  change (sieveInRS S).arrows (SimplicialComponents.homMk _)
  rw [← SimplicialComponents.homMk_comp (C := realizationSingularCategory C) g f]
  exact (sieveInRS S).downward_closed hf (SimplicialComponents.homMk g)

/-! ### Section 2: The enriched subfunctor and its nerve edge `monoOfHomotopySieve` -/

private def sieveSubKan {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (x : realizationSingularCategory C) : KanCat.{u} :=
  letI : (x ⟶[SSet.{u}] printedYonedaObject c).KanComplex := rsKan C x (printedYonedaObject c)
  ⟨(componentSubcomplex (x ⟶[SSet.{u}] printedYonedaObject c) (sieveComponentSet S x) : SSet.{u}),
    componentSubcomplex_kanComplex _ _⟩

private def fullRepKan {C : SSet.{u}} (c : C _⦋0⦌) (x : realizationSingularCategory C) : KanCat.{u} :=
  ⟨x ⟶[SSet.{u}] printedYonedaObject c, rsKan C x (printedYonedaObject c)⟩

private def sieveSubIncl {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (x : realizationSingularCategory C) :
    (sieveSubKan S x).obj ⟶ (fullRepKan c x).obj :=
  (componentSubcomplex (x ⟶[SSet.{u}] printedYonedaObject c) (sieveComponentSet S x)).ι

private abbrev sieveArrowObj {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (p : SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂) : KanCat.{u} :=
  match p.2.down with
  | ⟨0, _⟩ => sieveSubKan S p.1.unop
  | ⟨1, _⟩ => fullRepKan c p.1.unop

private def sievePrecompAction {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (x y : O (realizationSingularCategory C)) :
    (sieveSubKan S x.unop).obj ⊗ (x ⟶[SSet.{u}] y) ⟶ (sieveSubKan S y.unop).obj where
  app d := TypeCat.ofHom fun p ↦
    ⟨(eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).app d (p.2, p.1.val), by
      rcases d with ⟨d⟩
      intro i
      let α : op d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d i).op
      have hnat := ConcreteCategory.congr_hom
        ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).naturality α)
        (show ((y.unop ⟶[SSet.{u}] x.unop) ⊗ (x.unop ⟶[SSet.{u}] printedYonedaObject c)).obj (op d) from
          (p.2, p.1.val))
      change π₀.mk (((y.unop ⟶[SSet.{u}] printedYonedaObject c).map α)
        ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).app (op d) (p.2, p.1.val))) ∈
          sieveComponentSet S y.unop
      change ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).app (op ⦋0⦌))
          (((y.unop ⟶[SSet.{u}] x.unop).map α) p.2, ((x.unop ⟶[SSet.{u}] printedYonedaObject c).map α) p.1.val) =
        ((y.unop ⟶[SSet.{u}] printedYonedaObject c).map α)
          ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).app (op d) (p.2, p.1.val)) at hnat
      rw [← hnat]
      exact sieveComponentSet_closed S _ _ (p.1.property i)⟩
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).naturality α)
      (show ((y.unop ⟶[SSet.{u}] x.unop) ⊗ (x.unop ⟶[SSet.{u}] printedYonedaObject c)).obj d from
        (p.2, p.1.val))

private def fullPrecompAction {C : SSet.{u}} (c : C _⦋0⦌) (x y : O (realizationSingularCategory C)) :
    (fullRepKan c x.unop).obj ⊗ (x ⟶[SSet.{u}] y) ⟶ (fullRepKan c y.unop).obj where
  app d := TypeCat.ofHom fun p ↦
    (eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).app d (p.2, p.1)
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro p
    exact ConcreteCategory.congr_hom
      ((eComp SSet.{u} y.unop x.unop (printedYonedaObject c)).naturality α)
      (show ((y.unop ⟶[SSet.{u}] x.unop) ⊗ (x.unop ⟶[SSet.{u}] printedYonedaObject c)).obj d from
        (p.2, p.1))

private def sieveArrowAction {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (p q : SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂) :
    (sieveArrowObj S p).obj ⊗ (p ⟶[SSet.{u}] q) ⟶ (sieveArrowObj S q).obj :=
  match p, q with
  | (x, ULift.up ⟨0, _⟩), (y, ULift.up ⟨0, _⟩) =>
    (𝟙 _ ⊗ₘ fst _ _) ≫ sievePrecompAction S x y
  | (x, ULift.up ⟨1, _⟩), (y, ULift.up ⟨1, _⟩) =>
    (𝟙 _ ⊗ₘ fst _ _) ≫ fullPrecompAction c x y
  | (x, ULift.up ⟨0, _⟩), (y, ULift.up ⟨1, _⟩) =>
    (𝟙 _ ⊗ₘ fst _ _) ≫ sievePrecompAction S x y ≫ sieveSubIncl S y.unop
  | (_, ULift.up ⟨1, _⟩), (_, ULift.up ⟨0, _⟩) =>
    { app _ := TypeCat.ofHom fun z ↦
        False.elim (Nat.not_succ_le_zero 0
          (show (1 : Fin 2) ≤ 0 from (show ULift.up (1 : Fin 2) ⟶ ULift.up (0 : Fin 2) from z.2.2).down.down))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro z
        exact False.elim (Nat.not_succ_le_zero 0
          (show (1 : Fin 2) ≤ 0 from (show ULift.up (1 : Fin 2) ⟶ ULift.up (0 : Fin 2) from z.2.2).down.down)) }

private def sieveArrowVal {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (r : SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂)
    (d : SimplexCategoryᵒᵖ) : (sieveArrowObj S r).obj.obj d →
      (r.1.unop ⟶[SSet.{u}] printedYonedaObject c).obj d :=
  match r with
  | (_, ULift.up ⟨0, _⟩) => fun z ↦ z.val
  | (_, ULift.up ⟨1, _⟩) => fun z ↦ z

private theorem sieveArrowAction_val {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (p q : SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂)
    (d : SimplexCategoryᵒᵖ) (h : (sieveArrowObj S p).obj.obj d)
    (fg : (p ⟶[SSet.{u}] q).obj d) :
    sieveArrowVal S q d ((sieveArrowAction S p q).app d (h, fg)) =
      (eComp SSet.{u} q.1.unop p.1.unop (printedYonedaObject c)).app d (fg.1, sieveArrowVal S p d h) := by
  rcases p with ⟨x, ⟨⟨i, hi⟩⟩⟩
  rcases q with ⟨y, ⟨⟨j, hj⟩⟩⟩
  match i, j, hi, hj with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 1, 0, _, _ =>
    exact False.elim (Nat.not_succ_le_zero 0
      (show (1 : Fin 2) ≤ 0 from (show ULift.up (1 : Fin 2) ⟶ ULift.up (0 : Fin 2) from fg.2).down.down))
  | 1, 1, _, _ => rfl

private theorem sieveArrowObj_ext {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (r : SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂)
    (d : SimplexCategoryᵒᵖ) (z₁ z₂ : (sieveArrowObj S r).obj.obj d)
    (h : sieveArrowVal S r d z₁ = sieveArrowVal S r d z₂) : z₁ = z₂ := by
  rcases r with ⟨x, ⟨⟨i, hi⟩⟩⟩
  match i, hi with
  | 0, _ => exact Subtype.ext h
  | 1, _ => exact h

/-- The enriched functor `(realizationSingularCategory C)ᵒᵖ × [1] ⟶ KanCat.{u}`
encoding the monomorphism `U_S ↪ j(c)` for a sieve `S` on `c`. -/
private def sieveArrowEnrichedFunctor {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    EnrichedFunctor SSet.{u}
      (SimplicialCategoryProduct.obj (O (realizationSingularCategory C)) I₂) KanCat.{u} where
  obj := sieveArrowObj S
  map p q := MonoidalClosed.curry (sieveArrowAction S p q)
  map_id p := by
    change _ ≫ MonoidalClosed.curry (sieveArrowAction S p p) = MonoidalClosed.id _
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry, MonoidalClosed.id_eq]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨h, ⟨⟩⟩
    apply sieveArrowObj_ext S p d
    change sieveArrowVal S p d ((sieveArrowAction S p p).app d (h, (eId SSet.{u} p).app d PUnit.unit)) =
      sieveArrowVal S p d h
    rw [sieveArrowAction_val]
    exact id_cmp _
  map_comp p q r := by
    change eComp SSet.{u} p q r ≫ MonoidalClosed.curry (sieveArrowAction S p r) =
      (MonoidalClosed.curry (sieveArrowAction S p q) ⊗ₘ
        MonoidalClosed.curry (sieveArrowAction S q r)) ≫
        eComp SSet.{u} (sieveArrowObj S p) (sieveArrowObj S q) (sieveArrowObj S r)
    rw [RelativeNerve.kanComposition]
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨h, fg₁, fg₂⟩
    apply sieveArrowObj_ext S r d
    have hL := sieveArrowAction_val S p r d h ((eComp SSet.{u} p q r).app d (fg₁, fg₂))
    have hR1 : ((ihom.ev (sieveArrowObj S p).obj).app (sieveArrowObj S q).obj).app d
        ⟨h, (MonoidalClosed.curry (sieveArrowAction S p q)).app d fg₁⟩ =
        (sieveArrowAction S p q).app d (h, fg₁) :=
      eval_curry (sieveArrowAction S p q) h fg₁
    have hR2 : ((ihom.ev (sieveArrowObj S q).obj).app (sieveArrowObj S r).obj).app d
        ⟨(sieveArrowAction S p q).app d (h, fg₁),
          (MonoidalClosed.curry (sieveArrowAction S q r)).app d fg₂⟩ =
        (sieveArrowAction S q r).app d ((sieveArrowAction S p q).app d (h, fg₁), fg₂) :=
      eval_curry (sieveArrowAction S q r) _ fg₂
    change sieveArrowVal S r d ((sieveArrowAction S p r).app d (h, (eComp SSet.{u} p q r).app d (fg₁, fg₂))) =
      sieveArrowVal S r d (((ihom.ev (sieveArrowObj S q).obj).app (sieveArrowObj S r).obj).app d
        (((ihom.ev (sieveArrowObj S p).obj).app (sieveArrowObj S q).obj).app d
          (h, (MonoidalClosed.curry (sieveArrowAction S p q)).app d fg₁),
          (MonoidalClosed.curry (sieveArrowAction S q r)).app d fg₂))
    rw [hL, hR1, hR2, sieveArrowAction_val, sieveArrowAction_val]
    have hcomp1 : ((eComp SSet.{u} p q r).app d (fg₁, fg₂)).1 =
        (eComp SSet.{u} r.1.unop q.1.unop p.1.unop).app d (fg₂.1, fg₁.1) := rfl
    rw [hcomp1]
    exact congr($(e_assoc SSet.{u} r.1.unop q.1.unop p.1.unop (printedYonedaObject c)).app d
      (fg₂.1, fg₁.1, sieveArrowVal S p d h))

/-- The enriched label `C[Cᵒᵖ ⊗ Δ¹] ⟶ KanCat.{u}` for the sieve monomorphism `U_S ↪ j(c)`. -/
private def sieveArrowLabel {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    EnrichedFunctor SSet.{u} (R_coh.obj (C.op ⊗ (Δ[1] : SSet.{u}))) KanCat.{u} :=
  (coherentRealizationProductComparison C.op (Δ[1] : SSet.{u}) ≫
    SimplicialCategoryProduct.map
      (printedYonedaOppositeRealization C ≫ NativeCoherentOpposite.opHom (rsUnit C))
      intervalToI₂Realization).comp SSet.{u}
    (sieveArrowEnrichedFunctor S)

/-- The uncurried map `UL(Cᵒᵖ) ⊗ Δ¹ ⟶ spaces.{u}` classifying `U_S ↪ j(c)`. -/
private def sieveArrowUncurry {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    UL.obj C.op ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (𝟙 (UL.obj C.op) ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
    Functor.LaxMonoidal.μ UL C.op (Δ[1] : SSet.{u}) ≫
    UL.map (coherentRealizationAdjunction.unit.app (C.op ⊗ (Δ[1] : SSet.{u}))) ≫
    liftedSimplicialNerveMap (sieveArrowLabel S)

/-- The canonical monomorphism `U_S ↪ j(c)` in `presheaves C` associated to a sieve
`S : Sieve (HomotopyCategory.mk c)` on `c`. -/
def monoOfHomotopySieve {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  MonoidalClosed.curry (sieveArrowUncurry S)

/-- The canonical monomorphism `U_R ↪ j(c)` in `presheaves C` associated to an `ObjectSieve c`. -/
@[expose] def monoOfSieve {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    (R : ObjectSieve c) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  monoOfHomotopySieve ((sieveEquivObjectSieve c).symm R)

/-! ### Section 3: Target, evaluation, monomorphism property, and HTT Proposition 6.2.2.5 -/

private theorem sieveArrowUncurry_simplex {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (d : SimplexCategoryᵒᵖ)
    (s₁ : (UL.obj C.op).obj d) (s₂ : (Δ[1] : SSet.{u + 1}).obj d) :
    (sieveArrowUncurry S).app d (s₁, s₂) =
      (SimplicialCategoryProduct.pair
        ((opFunctor.map (topUnit C) ≫ (reversedNerveIso _).hom).app d s₁.down)
        (intervalToI₂Nerve.app d (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s₂).down))).comp
        SSet.{u} (sieveArrowEnrichedFunctor S) := by
  let s₂' : (Δ[1] : SSet.{u}).obj d := (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s₂).down)
  let E := (η.app (C.op ⊗ (Δ[1] : SSet.{u}))).app d (s₁.down, s₂')
  let F := R_coh.map (fst C.op (Δ[1] : SSet.{u})) ≫
    printedYonedaOppositeRealization C ≫ NativeCoherentOpposite.opHom (rsUnit C)
  let G := R_coh.map (snd C.op (Δ[1] : SSet.{u})) ≫ intervalToI₂Realization
  have hcomp : coherentRealizationProductComparison C.op (Δ[1] : SSet.{u}) ≫
      SimplicialCategoryProduct.map
        (printedYonedaOppositeRealization C ≫ NativeCoherentOpposite.opHom (rsUnit C))
        intervalToI₂Realization =
      SimplicialCategoryProduct.pair F G := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · simp [F, Category.assoc, coherentRealizationProductComparison_π₁_assoc]
    · simp [G, Category.assoc, coherentRealizationProductComparison_π₂_assoc]
  have hpair : E ≫ SimplicialCategoryProduct.pair F G =
      SimplicialCategoryProduct.pair (E ≫ F) (E ≫ G) := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _) <;>
      simp [Category.assoc]
  have hF : E ≫ F = (opFunctor.map (topUnit C) ≫ (reversedNerveIso _).hom).app d s₁.down := by
    change (η.app (C.op ⊗ (Δ[1] : SSet.{u})) ≫ N.map F).app d (s₁.down, s₂') = _
    dsimp only [F]
    have w : η.app (C.op ⊗ (Δ[1] : SSet.{u})) ≫ N.map (R_coh.map (fst C.op (Δ[1] : SSet.{u}))) =
        fst C.op (Δ[1] : SSet.{u}) ≫ η.app C.op := (η.naturality (fst C.op (Δ[1] : SSet.{u}))).symm
    rw [N.map_comp, ← Category.assoc, w, Category.assoc, unit_op_eq]
    rfl
  have hG : E ≫ G = intervalToI₂Nerve.app d s₂' := by
    change (η.app (C.op ⊗ (Δ[1] : SSet.{u})) ≫ N.map G).app d (s₁.down, s₂') = _
    dsimp only [G]
    have w : η.app (C.op ⊗ (Δ[1] : SSet.{u})) ≫ N.map (R_coh.map (snd C.op (Δ[1] : SSet.{u}))) =
        snd C.op (Δ[1] : SSet.{u}) ≫ η.app (Δ[1] : SSet.{u}) :=
      (η.naturality (snd C.op (Δ[1] : SSet.{u}))).symm
    have hunit : η.app (Δ[1] : SSet.{u}) ≫ N.map intervalToI₂Realization = intervalToI₂Nerve :=
      (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [N.map_comp, ← Category.assoc, w, Category.assoc, hunit]
    rfl
  have hprod : (Functor.LaxMonoidal.μ UL C.op (Δ[1] : SSet.{u})).app d
      ⟨s₁, (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s₂⟩ = ULift.up (s₁.down, s₂') :=
    liftedProduct_apply s₁ ((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s₂)
  change ((liftedSimplicialNerveMap (sieveArrowLabel S)).app d
    (UL.map (η.app (C.op ⊗ (Δ[1] : SSet.{u}))) |>.app d
      ((Functor.LaxMonoidal.μ UL C.op (Δ[1] : SSet.{u})).app d
        ⟨s₁, (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s₂⟩))) = _
  rw [hprod]
  change E.comp SSet.{u} (sieveArrowLabel S) = _
  unfold sieveArrowLabel
  rw [hcomp, ← EnrichedFunctor.comp_assoc]
  change (E ≫ SimplicialCategoryProduct.pair F G).comp SSet.{u} (sieveArrowEnrichedFunctor S) = _
  rw [hpair, hF, hG]

private theorem intervalToI₂Nerve_δ₀ (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u + 1}).obj d) :
    intervalToI₂Nerve.app d
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d ((stdSimplex.δ (0 : Fin 2)).app d s)).down) =
      constantLabel (cosimplicialThickening.obj d.unop) I₂ (ULift.up (1 : Fin 2)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) (fun i j ↦ ?_)
  · change ULift.up ((SimplexCategory.δ (0 : Fin 2)).toOrderHom _) = ULift.up (1 : Fin 2)
    congr 1
    exact Fin.ext (by simp [SimplexCategory.δ])
  · apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro x
    have hsub : Subsingleton (ULift.up (1 : Fin 2) ⟶ ULift.up (1 : Fin 2)) := inferInstance
    exact @Subsingleton.elim _ hsub _ _

private theorem sieveArrow_target_eq_hom_fixed {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) {D : SmallSimplicialCategory.{u}}
    (F : D ⟶ O (realizationSingularCategory C)) :
    (SimplicialCategoryProduct.pair F (constantLabel D I₂ (ULift.up (1 : Fin 2)))).comp SSet.{u}
        (sieveArrowEnrichedFunctor S) =
      (SimplicialCategoryProduct.pair F
        (constantLabel D (realizationSingularCategory C) (printedYonedaObject c))).comp SSet.{u}
        (coherentTwoVariableHom (realizationSingularCategory C) (rsKan C)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change _ ≫ MonoidalClosed.curry (sieveArrowAction S (F.obj x, ULift.up 1) (F.obj y, ULift.up 1)) =
    _ ≫ MonoidalClosed.curry (homAction (F.obj x, printedYonedaObject c)
      (F.obj y, printedYonedaObject c))
  apply uncurry_injective
  simp only [uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨h, f⟩
  change (eComp SSet.{u} (F.obj y).unop (F.obj x).unop (printedYonedaObject c)).app d
      ((F.map x y).app d f, h) =
    cmp (x := (F.obj y).unop) (y := (F.obj x).unop) (z := printedYonedaObject c)
      ((F.map x y).app d f)
      (cmp (x := (F.obj x).unop) (y := printedYonedaObject c) (z := printedYonedaObject c)
        h (idAt (printedYonedaObject c) d))
  with_unfolding_all rw [cmp_id (a := (F.obj x).unop) (b := printedYonedaObject c) h]

/-- The target of `monoOfHomotopySieve S` is the representable presheaf `j(c)`. -/
theorem monoOfHomotopySieve_target {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    edgeTarget (monoOfHomotopySieve S) = printedYonedaVertex c := by
  have hconst : stdSimplex.δ (0 : Fin 2) ≫ monoOfHomotopySieve S =
      SSet.const (printedYonedaVertex c) := by
    have hRHS : (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C) =
        SSet.const (ULift.up c) ≫ printedYonedaEmbedding C := by
      rw [SSet.const_comp]
    rw [hRHS]
    apply uncurry_injective
    rw [monoOfHomotopySieve, printedYonedaEmbedding, uncurry_natural_left, uncurry_curry,
      uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s₁, s₂⟩
    change (sieveArrowUncurry S).app d (s₁, (stdSimplex.δ (0 : Fin 2)).app d s₂) =
      (printedYonedaMap C).app d
        ((Functor.LaxMonoidal.μ UL C.op C).app d
          (s₁, (SSet.const (ULift.up c) : (Δ[0] : SSet.{u + 1}) ⟶ UL.obj C).app d s₂))
    rw [sieveArrowUncurry_simplex, intervalToI₂Nerve_δ₀, liftedProduct_apply,
      printedYonedaMap_simplex]
    have hs₂ : ((SSet.const (ULift.up c) : (Δ[0] : SSet.{u + 1}) ⟶ UL.obj C).app d s₂).down =
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C).app d (stdSimplex.isTerminalObj₀.from _ |>.app d s₁.down) :=
      rfl
    rw [hs₂, topUnit_const]
    exact sieveArrow_target_eq_hom_fixed S _
  have h0 : (stdSimplex.δ (0 : Fin 2) ≫ monoOfHomotopySieve S).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hconst (op ⦋0⦌)) _
  have hδ : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
    stdSimplex.obj₀Equiv.injective rfl
  have hc0 : (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = printedYonedaVertex c := by
    simp [SSet.const_app, SimplexCategory.const_eq_id]
  change (monoOfHomotopySieve S).app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _ at h0
  rw [hδ, hc0] at h0
  exact h0

/-- The target of `monoOfSieve R` is `j(c)`. -/
theorem monoOfSieve_target {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    (R : ObjectSieve c) :
    edgeTarget (monoOfSieve R) = printedYonedaVertex c :=
  monoOfHomotopySieve_target _

private theorem monoOfHomotopySieve_eval_simplex {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (d : C _⦋0⦌) :
    SSet.yonedaEquiv (monoOfHomotopySieve S ≫
        evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}) =
      (SimplicialCategoryProduct.pair
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) (O (realizationSingularCategory C))
          (op (printedYonedaObject d)))
        (intervalToI₂Nerve.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).comp
        SSet.{u} (sieveArrowEnrichedFunctor S) := by
  have heval : monoOfHomotopySieve S ≫
      evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} =
      lift (SSet.const (printedYonedaEvaluationVertex d)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        sieveArrowUncurry S := by
    rw [comp_evalAtVertex, monoOfHomotopySieve, uncurry_curry]
  rw [heval]
  change (sieveArrowUncurry S).app (op ⦋1⦌)
      ((SSet.const (printedYonedaEvaluationVertex d)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = _
  rw [sieveArrowUncurry_simplex]
  have h1 : (opFunctor.map (topUnit C) ≫ (reversedNerveIso _).hom).app (op ⦋1⦌)
      (((SSet.const (printedYonedaEvaluationVertex d)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).down) =
      constantLabel (cosimplicialThickening.obj ⦋1⦌) (O (realizationSingularCategory C))
        (op (printedYonedaObject d)) :=
    oppositeUnit_constant C d (op ⦋1⦌)
      ((SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
  have h2 : (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).down) =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := rfl
  rw [h1, h2]

private theorem monoOfHomotopySieve_eval_simplicialNerveEdgeHom {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) (d : C _⦋0⦌) :
    let σ := SSet.yonedaEquiv (monoOfHomotopySieve S ≫
      evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u})
    ∃ (h0 : σ.obj ⟨⟨0⟩⟩ = sieveSubKan S (printedYonedaObject d))
      (h1 : σ.obj ⟨⟨1⟩⟩ = fullRepKan c (printedYonedaObject d)),
      eqToHom h0.symm ≫ simplicialNerveEdgeHom σ ≫ eqToHom h1 =
        ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) := by
  intro σ
  have hσ := monoOfHomotopySieve_eval_simplex S d
  let F : spaces.{u} _⦋1⦌ :=
    (SimplicialCategoryProduct.pair
      (constantLabel (cosimplicialThickening.obj ⦋1⦌) (O (realizationSingularCategory C))
        (op (printedYonedaObject d)))
      (intervalToI₂Nerve.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).comp
      SSet.{u} (sieveArrowEnrichedFunctor S)
  change σ = F at hσ
  have hF : simplicialNerveEdgeHom F =
      ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) := by
    apply (eHomEquiv SSet.{u}).injective
    apply uncurry_injective
    rw [simplicialNerveEdgeHom, eHomEquiv_thickeningFunctorHom]
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; rintro ⟨h, ⟨⟩⟩
    change ((ihom.ev (sieveSubKan S (printedYonedaObject d)).obj).app
        (fullRepKan c (printedYonedaObject d)).obj).app e
        (h, (MonoidalClosed.curry (sieveArrowAction S
          (op (printedYonedaObject d), ULift.up 0) (op (printedYonedaObject d), ULift.up 1))).app e
          ((eId SSet.{u} (op (printedYonedaObject d))).app e PUnit.unit, _)) =
      h.val
    rw [eval_curry]
    change (eComp SSet.{u} (printedYonedaObject d) (printedYonedaObject d) (printedYonedaObject c)).app e
      ((eId SSet.{u} (printedYonedaObject d)).app e PUnit.unit, h.val) = h.val
    exact id_cmp h.val
  have hgen : ∀ (σ' : spaces.{u} _⦋1⦌), σ' = F →
      ∃ (h0 : σ'.obj ⟨⟨0⟩⟩ = sieveSubKan S (printedYonedaObject d))
        (h1 : σ'.obj ⟨⟨1⟩⟩ = fullRepKan c (printedYonedaObject d)),
        eqToHom h0.symm ≫ simplicialNerveEdgeHom σ' ≫ eqToHom h1 =
          ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) := by
    rintro _ rfl
    exact ⟨rfl, rfl, by simpa using hF⟩
  exact hgen σ hσ

/-- `monoOfHomotopySieve S` is a monomorphism in `presheaves C`. -/
theorem isMonomorphism_monoOfHomotopySieve {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (monoOfHomotopySieve S))) := by
  rw [isMonomorphism_presheaves_iff_eval]
  intro v
  obtain ⟨d, rfl⟩ : ∃ d : C _⦋0⦌, v = printedYonedaEvaluationVertex d :=
    ⟨opObjEquiv v.down, by cases v with | up w => exact congrArg ULift.up (opObjEquiv.symm_apply_apply w).symm⟩
  let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  let σ : spaces.{u} _⦋1⦌ := SSet.yonedaEquiv (monoOfHomotopySieve S ≫ ev)
  change IsTruncatedMorphism (-1) (Edge.mk' σ)
  rw [isTruncatedMorphism_spaces_iff]
  obtain ⟨h0, h1, hhom⟩ := monoOfHomotopySieve_eval_simplicialNerveEdgeHom S d
  have hspaces : spacesHom (Edge.mk' σ) =
      eqToHom ((congrArg spaces.vertexEquiv (Edge.mk' σ).src_eq.symm).trans h0) ≫
        ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) ≫
      eqToHom (h1.symm.trans (congrArg spaces.vertexEquiv (Edge.mk' σ).tgt_eq)) := by
    change eqToHom _ ≫ simplicialNerveEdgeHom σ ≫ eqToHom _ = _
    have hmid : simplicialNerveEdgeHom σ =
        eqToHom h0 ≫ ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) ≫ eqToHom h1.symm := by
      dsimp only [σ, ev]
      rw [← hhom]; simp
    rw [hmid]
    simp
  rw [hspaces]
  have htr_eqToHom : ∀ {A B A' B' : KanCat.{u}} (hA : A = A') (hB : B' = B) (f : A' ⟶ B'),
      IsTruncatedKanMap (-1) f.hom →
      IsTruncatedKanMap (-1) (eqToHom hA ≫ f ≫ eqToHom hB).hom := by
    rintro _ _ _ _ rfl rfl f hf
    simpa using hf
  let : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c).KanComplex :=
    rsKan C (printedYonedaObject d) (printedYonedaObject c)
  exact htr_eqToHom _ _ (ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)))
    (isTruncatedKanMap_neg_one_componentSubcomplex_ι _ _)

/-- `monoOfSieve R` is a monomorphism in `presheaves C`. -/
theorem isMonomorphism_monoOfSieve {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    (R : ObjectSieve c) :
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R))) :=
  isMonomorphism_monoOfHomotopySieve _

/-! #### Identifying the homotopy sieve of `monoOfHomotopySieve S` -/

private theorem subsingleton_componentHom_interval :
    Subsingleton (SimplicialComponents.of (C := cosimplicialThickening.{u}.obj ⦋1⦌) ⟨⟨0⟩⟩ ⟶
      SimplicialComponents.of (C := cosimplicialThickening.{u}.obj ⦋1⦌) ⟨⟨1⟩⟩) := by
  have hpath : Subsingleton ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) := by
    refine ⟨fun p q ↦ SimplicialThickening.hom_ext _ _ p q fun t ↦ ?_⟩
    have h (p : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) :
        t ∈ p.I ↔ ULift.up (0 : Fin 2) ≤ t ∧ t ≤ ULift.up (1 : Fin 2) := by
      refine ⟨fun h ↦ ⟨p.left_le t h, p.le_right t h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
      rcases t with ⟨⟨k, hk⟩⟩
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact p.left
      · exact p.right
    rw [h, h]
  have h0 : Subsingleton (((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌) :=
    ⟨fun p q ↦ CategoryTheory.Functor.ext (fun _ ↦ @Subsingleton.elim _ hpath _ _)
      fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨pf, rfl⟩ := SimplicialComponents.homMk_surjective _ _ f
  obtain ⟨pg, rfl⟩ := SimplicialComponents.homMk_surjective _ _ g
  rw [@Subsingleton.elim _ h0 pf pg]

private theorem topUnit_edge_eq_rsComponentFunctor {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : C.Edge x y) :
    let F : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory C :=
      (topUnit C).app (op ⦋1⦌) e.edge
    have h0 : F.obj ⟨⟨0⟩⟩ = printedYonedaObject x := by
      have hδ : (N.obj (realizationSingularCategory C)).δ 1 ((topUnit C).app (op ⦋1⦌) e.edge) =
          (topUnit C).app (op ⦋0⦌) x :=
        ((SSet.δ_naturality_apply (topUnit C) 1 e.edge).symm).trans
          (congrArg ((topUnit C).app (op ⦋0⦌)) e.src_eq)
      exact (coherentNerveVertexEquiv_eval _).symm.trans
        ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
          (printedYonedaObject_unit x))
    have h1 : F.obj ⟨⟨1⟩⟩ = printedYonedaObject y := by
      have hδ : (N.obj (realizationSingularCategory C)).δ 0 ((topUnit C).app (op ⦋1⦌) e.edge) =
          (topUnit C).app (op ⦋0⦌) y :=
        ((SSet.δ_naturality_apply (topUnit C) 0 e.edge).symm).trans
          (congrArg ((topUnit C).app (op ⦋0⦌)) e.tgt_eq)
      exact (coherentNerveVertexEquiv_eval _).symm.trans
        ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
          (printedYonedaObject_unit y))
    eqToHom (congrArg SimplicialComponents.of h0.symm) ≫
      SimplicialComponents.homMk ((eHomEquiv SSet.{u}
        (thickeningFunctorHom (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C))
          F thickenedIntervalPath)).app (op ⦋0⦌) PUnit.unit) ≫
      eqToHom (congrArg SimplicialComponents.of h1) =
    eqToHom (rsComponentFunctor_obj_mk C x).symm ≫
      (rsComponentFunctor C).map (homMk e) ≫
      eqToHom (rsComponentFunctor_obj_mk C y) := by
  intro F h0 h1
  let a : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  have ha : F = (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫
      R_coh.map a ≫ rsUnit C := by
    have hgen := coherentRealizationAdjunction_generator (rsUnit C) a
    have htop : coherentRealizationAdjunction.homEquiv C (realizationSingularCategory C) (rsUnit C) =
        topUnit C := by
      rw [topologicalUnit_eq]
      exact coherentRealizationAdjunction.homEquiv_unit _ _ _
    rw [htop, SSet.yonedaEquiv.apply_symm_apply] at hgen
    exact hgen
  let I : SmallSimplicialCategory.{u} := cosimplicialThickening.obj ⦋1⦌
  let eStd : R_coh.obj (Δ[1] : SSet.{u}) ≅ I := coherentRealizationStdSimplexIso.app ⦋1⦌
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hv0 : a.app (op ⦋0⦌) v0 = x :=
    (edge_δ_one a).symm.trans ((congrArg (C.δ 1) (SSet.yonedaEquiv.apply_symm_apply e.edge)).trans e.src_eq)
  have hv1 : a.app (op ⦋0⦌) v1 = y :=
    (edge_δ_zero a).symm.trans ((congrArg (C.δ 0) (SSet.yonedaEquiv.apply_symm_apply e.edge)).trans e.tgt_eq)
  have hobj_inv (i : Fin 2) :
      eStd.hom.obj (printedYonedaObject (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) =
        ⟨ULift.up i⟩ := by
    have hinv_id := congrArg (fun g : I ⟶ I ↦ g.obj ⟨ULift.up i⟩) eStd.inv_hom_id
    have hi : (eStd.inv).obj ⟨ULift.up i⟩ =
        printedYonedaObject (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) := by
      let δi : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      have hnat := coherentRealizationStdSimplexIso.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      have hpt := congrArg (fun g : cosimplicialThickening.obj ⦋0⦌ ⟶ R_coh.obj (Δ[1] : SSet.{u}) ↦
        g.obj ⟨ULift.up 0⟩) hnat
      have h0pt : (coherentRealizationStdSimplexIso.inv.app ⦋0⦌).obj ⟨ULift.up 0⟩ =
          printedYonedaObject (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) := by
        apply (asIso (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u}))).toEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have hv := (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv.naturality δi)
        (stdSimplex.obj₀Equiv.symm 0)).symm
      change (eStd.inv).obj ⟨ULift.up i⟩ =
        (R_coh.map δi).obj ((coherentRealizationStdSimplexIso.inv.app ⦋0⦌).obj ⟨ULift.up 0⟩) at hpt
      rw [hpt, h0pt]
      exact hv.trans (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.injective rfl))
    rw [← hi]
    exact hinv_id
  let m1 : SimplicialComponents.of (C := I) ⟨⟨0⟩⟩ ⟶ SimplicialComponents.of (C := I) ⟨⟨1⟩⟩ :=
    SimplicialComponents.homMk ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit)
  let F1 : (Δ[1] : SSet.{u}).HomotopyCategory ⥤
      SimplicialComponents.ComponentCategory.{u} (R_coh.obj (Δ[1] : SSet.{u})) :=
    (coherentRealizationComponentsIso.inv.app (Δ[1] : SSet.{u})).toFunctor
  let G_int : (Δ[1] : SSet.{u}).HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u} I :=
    F1 ⋙ SimplicialComponents.componentFunctor eStd.hom
  have hG_obj (i : Fin 2) :
      G_int.obj (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm i)) =
        SimplicialComponents.of (C := I) ⟨ULift.up i⟩ := by
    dsimp only [G_int, Functor.comp_obj]
    have hcoh : F1.obj (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm i)) =
        SimplicialComponents.of (printedYonedaObject (stdSimplex.obj₀Equiv.symm i)) := by
      have hv := coherentRealizationComponentsIso_vertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
      have hinv := congrArg F1.obj hv
      have hcomp := Functor.congr_obj (congrArg Cat.Hom.toFunctor
        (coherentRealizationComponentsIso.hom_inv_id_app (Δ[1] : SSet.{u})))
        (SimplicialComponents.of.{u, u} (C := R_coh.obj (Δ[1] : SSet.{u}))
          (printedYonedaObject (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)))
      exact hinv.symm.trans hcomp
    rw [hcoh]
    exact congrArg SimplicialComponents.of (hobj_inv i)
  let m2 : SimplicialComponents.of (C := I) ⟨⟨0⟩⟩ ⟶ SimplicialComponents.of (C := I) ⟨⟨1⟩⟩ :=
    eqToHom (hG_obj 0).symm ≫ G_int.map (homMk (edgeOfMap (𝟙 (Δ[1] : SSet.{u})))) ≫ eqToHom (hG_obj 1)
  have hm : m1 = m2 := @Subsingleton.elim _ subsingleton_componentHom_interval m1 m2
  have hmap := congrArg (SimplicialComponents.componentFunctor F).map hm
  have hL : (SimplicialComponents.componentFunctor F).map m1 =
      SimplicialComponents.homMk ((eHomEquiv SSet.{u}
        (thickeningFunctorHom (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C))
          F thickenedIntervalPath)).app (op ⦋0⦌) PUnit.unit) := by
    change SimplicialComponents.homMk ((F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) _) = _
    congr 1
  have hR_fun : G_int ⋙ SimplicialComponents.componentFunctor F =
      mapHomotopyCategory a ⋙ rsComponentFunctor C := by
    let FC : C.HomotopyCategory ⥤
        SimplicialComponents.ComponentCategory.{u} (R_coh.obj C) :=
      (coherentRealizationComponentsIso.inv.app C).toFunctor
    have hnat : mapHomotopyCategory a ⋙ FC =
        F1 ⋙ SimplicialComponents.componentFunctor (R_coh.map a) :=
      congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.inv.naturality a)
    change (F1 ⋙ SimplicialComponents.componentFunctor eStd.hom) ⋙
        SimplicialComponents.componentFunctor F =
      mapHomotopyCategory a ⋙ FC ⋙ SimplicialComponents.componentFunctor (rsUnit C)
    rw [Functor.assoc, ← SimplicialComponents.componentFunctor_comp, ha]
    have he : eStd.hom ≫ eStd.inv ≫ R_coh.map a ≫ rsUnit C = R_coh.map a ≫ rsUnit C := by
      rw [← Category.assoc, eStd.hom_inv_id, Category.id_comp]
    change F1 ⋙ SimplicialComponents.componentFunctor (eStd.hom ≫ eStd.inv ≫ R_coh.map a ≫ rsUnit C) = _
    rw [he]
    change F1 ⋙ SimplicialComponents.componentFunctor (EnrichedFunctor.comp SSet.{u} (R_coh.map a) (rsUnit C)) = _
    rw [SimplicialComponents.componentFunctor_comp, ← Functor.assoc, ← hnat, Functor.assoc]
  have hmap_edge : (mapHomotopyCategory a).map (homMk (edgeOfMap (𝟙 (Δ[1] : SSet.{u})))) =
      eqToHom (congrArg HomotopyCategory.mk hv0) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hv1).symm := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    have heq : ((edgeOfMap (𝟙 (Δ[1] : SSet.{u}))).map a).edge = e.edge := by
      change a.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = e.edge
      have h1 : a.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = SSet.yonedaEquiv a := rfl
      rw [h1]
      exact SSet.yonedaEquiv.apply_symm_apply e.edge
    have hgen : ∀ {u₁ u₂ : C _⦋0⦌} (h₁ : u₁ = x) (h₂ : u₂ = y) (e' : C.Edge u₁ u₂),
        e'.edge = e.edge →
        homMk e' = eqToHom (congrArg HomotopyCategory.mk h₁) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk h₂).symm := by
      rintro _ _ rfl rfl e' he'
      simp [Edge.ext he']
    exact hgen hv0 hv1 _ heq
  have hR : (SimplicialComponents.componentFunctor F).map m2 =
      eqToHom (congrArg SimplicialComponents.of h0) ≫
        eqToHom (rsComponentFunctor_obj_mk C x).symm ≫
        (rsComponentFunctor C).map (homMk e) ≫
        eqToHom (rsComponentFunctor_obj_mk C y) ≫
        eqToHom (congrArg SimplicialComponents.of h1).symm := by
    dsimp only [m2]
    rw [Functor.map_comp, Functor.map_comp]
    have hmid := Functor.congr_hom hR_fun (homMk (edgeOfMap (𝟙 (Δ[1] : SSet.{u}))))
    dsimp only [Functor.comp_map] at hmid
    rw [hmid, hmap_edge, Functor.map_comp, Functor.map_comp]
    simp [eqToHom_map, Category.assoc]
  rw [hL, hR] at hmap
  rw [hmap]
  simp [Category.assoc]

private theorem isIso_of_bijective_precomp {𝒞 : Type u} [Category.{u} 𝒞] {X : 𝒞}
    (α : X ⟶ X) (hbij : Function.Bijective (fun f : X ⟶ X ↦ α ≫ f)) : IsIso α := by
  obtain ⟨β, hαβ⟩ := hbij.2 (𝟙 X)
  change α ≫ β = 𝟙 X at hαβ
  have hβα : β ≫ α = 𝟙 X := hbij.1 (by
    change α ≫ (β ≫ α) = α ≫ 𝟙 X
    rw [← Category.assoc, hαβ, Category.id_comp, Category.comp_id])
  exact ⟨⟨β, hαβ, hβα⟩⟩

private theorem range_mapπ₀_componentSubcomplex_ι {Y : SSet.{u}} [Y.KanComplex]
    (P : Set (π₀ Y)) {A B : KanCat.{u}} (f : A ⟶ B)
    (hA : A = KanCat.of (componentSubcomplex Y P : SSet.{u}))
    (hB : B = KanCat.of Y)
    (hf : f ≫ eqToHom hB = eqToHom hA ≫ ObjectProperty.homMk (componentSubcomplex Y P).ι)
    (y : π₀ B.obj) :
    (∃ x : π₀ A.obj, mapπ₀ f.hom x = y) ↔
      mapπ₀ (eqToHom hB).hom y ∈ P := by
  subst hA hB
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  rw [hf]
  change (∃ x, mapπ₀ (componentSubcomplex Y P).ι x = y) ↔ mapπ₀ (𝟙 Y) y ∈ P
  rw [mapπ₀_id_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := π₀.mk_surjective x
    rw [mapπ₀_mk]
    have hz := z.property 0
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [hconst, op_id, CategoryTheory.Functor.map_id] at hz
    exact hz
  · intro hy
    obtain ⟨g, rfl⟩ := π₀.mk_surjective y
    let z : (componentSubcomplex Y P : SSet.{u}) _⦋0⦌ :=
      ⟨g, fun i ↦ by
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [hconst, op_id, CategoryTheory.Functor.map_id]
        exact hy⟩
    exact ⟨π₀.mk z, mapπ₀_mk _ z⟩

private theorem printedYoneda_eval_vertex {C : SSet.{u}} (d w : C _⦋0⦌) :
    spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
        presheaves C ⟶ spaces.{u}).app (op ⦋0⦌) (printedYonedaVertex w)) =
      fullRepKan w (printedYonedaObject d) := by
  have hev := ConcreteCategory.congr_hom
    (NatTrans.congr_app (printedYonedaEmbedding_evaluation d) (op ⦋0⦌))
    (ULift.up.{u + 1} w : (UL.obj C) _⦋0⦌)
  change (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} : presheaves C ⟶ spaces.{u}).app
      (op ⦋0⦌) (printedYonedaVertex w) =
    (liftedSimplicialNerveMap (printedYonedaEvaluationLabel d)).app (op ⦋0⦌)
      (ULift.up.{u + 1} ((topUnit C).app (op ⦋0⦌) w)) at hev
  rw [hev]
  change (printedYonedaEvaluationLabel d).obj (((topUnit C).app (op ⦋0⦌) w).obj ⟨⟨0⟩⟩) =
    (printedYonedaEvaluationLabel d).obj (printedYonedaObject w)
  exact congrArg (printedYonedaEvaluationLabel d).obj
    ((coherentNerveVertexEquiv_eval _).symm.trans (printedYonedaObject_unit w))

private theorem printedYoneda_eval_edge_naturality {C : SSet.{u}} (d a b : C _⦋0⦌)
    (e : C.Edge a b)
    (p : (printedYonedaHomotopyFunctor C ⋙
      mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
        presheaves C ⟶ spaces.{u}) ⋙ spacesπ₀).obj (HomotopyCategory.mk a)) :
    (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject b)).symm
        (mapπ₀ (eqToHom (printedYoneda_eval_vertex d b)).hom
          ((printedYonedaHomotopyFunctor C ⋙
            mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
              presheaves C ⟶ spaces.{u}) ⋙ spacesπ₀).map (homMk e) p)) ≫
        eqToHom (rsComponentFunctor_obj_mk C b).symm =
      ((SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject a)).symm
          (mapπ₀ (eqToHom (printedYoneda_eval_vertex d a)).hom p) ≫
        eqToHom (rsComponentFunctor_obj_mk C a).symm) ≫
        (rsComponentFunctor C).map (homMk e) := by
  let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  let F : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory C :=
    (topUnit C).app (op ⦋1⦌) e.edge
  have hF0 : F.obj ⟨⟨0⟩⟩ = printedYonedaObject a := by
    have hδ : (N.obj (realizationSingularCategory C)).δ 1 ((topUnit C).app (op ⦋1⦌) e.edge) =
        (topUnit C).app (op ⦋0⦌) a :=
      ((SSet.δ_naturality_apply (topUnit C) 1 e.edge).symm).trans
        (congrArg ((topUnit C).app (op ⦋0⦌)) e.src_eq)
    exact (coherentNerveVertexEquiv_eval _).symm.trans
      ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
        (printedYonedaObject_unit a))
  have hF1 : F.obj ⟨⟨1⟩⟩ = printedYonedaObject b := by
    have hδ : (N.obj (realizationSingularCategory C)).δ 0 ((topUnit C).app (op ⦋1⦌) e.edge) =
        (topUnit C).app (op ⦋0⦌) b :=
      ((SSet.δ_naturality_apply (topUnit C) 0 e.edge).symm).trans
        (congrArg ((topUnit C).app (op ⦋0⦌)) e.tgt_eq)
    exact (coherentNerveVertexEquiv_eval _).symm.trans
      ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
        (printedYonedaObject_unit b))
  let σ : spaces.{u} _⦋1⦌ := F.comp SSet.{u} (printedYonedaEvaluationLabel d)
  let e_ev : spaces.{u}.Edge (ev.app (op ⦋0⦌) (printedYonedaVertex a))
      (ev.app (op ⦋0⦌) (printedYonedaVertex b)) :=
    (Edge.mk (ULift.up.{u + 1} e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)).map
      (printedYonedaEmbedding C ≫ ev)
  have he_ev : e_ev.edge = σ := by
    change (printedYonedaEmbedding C ≫ ev).app (op ⦋1⦌) (ULift.up.{u + 1} e.edge) = σ
    rw [printedYonedaEmbedding_evaluation d]
    rfl
  have hG_map : (printedYonedaHomotopyFunctor C ⋙ mapHomotopyCategory ev ⋙ spacesπ₀).map
      (homMk e) p = mapπ₀ (spacesHom e_ev).hom p := by
    have h1 : (printedYonedaHomotopyFunctor C ⋙ mapHomotopyCategory ev).map (homMk e) =
        homMk e_ev := by
      change (mapHomotopyCategory ev).map ((mapHomotopyCategory (printedYonedaEmbedding C)).map
        ((uliftHomotopyCategoryFunctor C).map (homMk e))) = homMk e_ev
      rw [uliftHomotopyCategoryFunctor_map_homMk, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk]
      rfl
    exact (congrArg (fun g ↦ spacesπ₀.map g p) h1).trans (spacesπ₀_map_homMk e_ev p)
  let fF := thickeningFunctorHom
    (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C)) F thickenedIntervalPath
  have hσ_hom : ∀ (g : (printedYonedaObject d ⟶[SSet.{u}] F.obj ⟨⟨0⟩⟩) _⦋0⦌),
      (simplicialNerveEdgeHom σ).hom.app (op ⦋0⦌) g =
        (eComp SSet.{u} (printedYonedaObject d) (F.obj ⟨⟨0⟩⟩) (F.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌)
          (g, (eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit) := by
    intro g
    have h1 : eHomEquiv SSet.{u} (simplicialNerveEdgeHom σ) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom σ thickenedIntervalPath
    have h2 := congrArg (fun k : 𝟙_ SSet.{u} ⟶ (σ.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σ.obj ⟨⟨1⟩⟩) ↦
      ((ihom.ev (σ.obj ⟨⟨0⟩⟩).obj).app (σ.obj ⟨⟨1⟩⟩).obj).app (op ⦋0⦌) (g, k.app (op ⦋0⦌) PUnit.unit)) h1
    have hL : ((ihom.ev (σ.obj ⟨⟨0⟩⟩).obj).app (σ.obj ⟨⟨1⟩⟩).obj).app (op ⦋0⦌)
        (g, (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σ)).app (op ⦋0⦌) PUnit.unit) =
        (simplicialNerveEdgeHom σ).hom.app (op ⦋0⦌) g := rfl
    rw [hL] at h2
    rw [h2]
    have hFpath : (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit) =
        (eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit := by
      have := eHomEquiv_thickeningFunctorHom
        (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C)) F thickenedIntervalPath
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) PUnit.unit).symm
    change ((ihom.ev (printedYonedaObject d ⟶[SSet.{u}] F.obj ⟨⟨0⟩⟩)).app
        (printedYonedaObject d ⟶[SSet.{u}] F.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌)
        (g, (MonoidalClosed.curry (homAction (op (printedYonedaObject d), F.obj ⟨⟨0⟩⟩)
          (op (printedYonedaObject d), F.obj ⟨⟨1⟩⟩))).app (op ⦋0⦌)
          ((eId SSet.{u} (op (printedYonedaObject d))).app (op ⦋0⦌) PUnit.unit,
            (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
              ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit))) = _
    rw [eval_curry, hFpath]
    change cmp (idAt (printedYonedaObject d) (op ⦋0⦌))
        (cmp g ((eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit)) = _
    with_unfolding_all rw [id_cmp]
  rw [hG_map]
  have hmap_comp : mapπ₀ (eqToHom (printedYoneda_eval_vertex d b)).hom (mapπ₀ (spacesHom e_ev).hom p) =
      mapπ₀ ((eqToHom (printedYoneda_eval_vertex d a).symm ≫ spacesHom e_ev ≫
        eqToHom (printedYoneda_eval_vertex d b)).hom)
        (mapπ₀ (eqToHom (printedYoneda_eval_vertex d a)).hom p) := by
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun k : spaces.vertexEquiv (ev.app (op ⦋0⦌) (printedYonedaVertex a)) ⟶
        fullRepKan b (printedYonedaObject d) ↦ mapπ₀ k.hom p) (by simp)
  rw [hmap_comp]
  obtain ⟨g, hg⟩ := π₀.mk_surjective (mapπ₀ (eqToHom (printedYoneda_eval_vertex d a)).hom p)
  rw [← hg, mapπ₀_mk]
  have hσ_eq_hom : ∀ (e' : spaces.{u}.Edge (ev.app (op ⦋0⦌) (printedYonedaVertex a))
      (ev.app (op ⦋0⦌) (printedYonedaVertex b))) (he' : e'.edge = σ)
      (ha' : fullRepKan a (printedYonedaObject d) = σ.obj ⟨⟨0⟩⟩)
      (hb' : σ.obj ⟨⟨1⟩⟩ = fullRepKan b (printedYonedaObject d)),
      eqToHom (printedYoneda_eval_vertex d a).symm ≫ spacesHom e' ≫
        eqToHom (printedYoneda_eval_vertex d b) =
        eqToHom ha' ≫ simplicialNerveEdgeHom σ ≫ eqToHom hb' := by
    intro e' he' ha' hb'
    unfold spacesHom
    have hgen : ∀ (s₁ s₂ : spaces.{u} _⦋1⦌) (hs : s₁ = s₂),
        simplicialNerveEdgeHom s₁ =
          eqToHom (by rw [hs]) ≫ simplicialNerveEdgeHom s₂ ≫ eqToHom (by rw [hs]) := by
      rintro s _ rfl; simp
    rw [hgen e'.edge σ he']
    simp [Category.assoc]
  have ha' : fullRepKan a (printedYonedaObject d) = σ.obj ⟨⟨0⟩⟩ := by
    change fullRepKan a (printedYonedaObject d) =
      ⟨printedYonedaObject d ⟶[SSet.{u}] F.obj ⟨⟨0⟩⟩, rsKan C _ _⟩
    rw [hF0]; rfl
  have hb' : σ.obj ⟨⟨1⟩⟩ = fullRepKan b (printedYonedaObject d) := by
    change (⟨printedYonedaObject d ⟶[SSet.{u}] F.obj ⟨⟨1⟩⟩, rsKan C _ _⟩ : KanCat.{u}) =
      fullRepKan b (printedYonedaObject d)
    rw [hF1]; rfl
  rw [hσ_eq_hom e_ev he_ev ha' hb']
  have hcomp_tr : ∀ (u₀ u₁ : realizationSingularCategory C)
      (hu₀ : u₀ = printedYonedaObject a) (hu₁ : u₁ = printedYonedaObject b)
      (m : (⟨printedYonedaObject d ⟶[SSet.{u}] u₀, rsKan C _ _⟩ : KanCat.{u}) ⟶
        (⟨printedYonedaObject d ⟶[SSet.{u}] u₁, rsKan C _ _⟩ : KanCat.{u}))
      (f₀₁ : (u₀ ⟶[SSet.{u}] u₁) _⦋0⦌)
      (hm : ∀ x, m.hom.app (op ⦋0⦌) x = (eComp SSet.{u} (printedYonedaObject d) u₀ u₁).app (op ⦋0⦌) (x, f₀₁)),
      SimplicialComponents.homMk (((eqToHom (show fullRepKan a (printedYonedaObject d) =
          ⟨printedYonedaObject d ⟶[SSet.{u}] u₀, rsKan C _ _⟩ by rw [hu₀]; rfl)) ≫ m ≫
        (eqToHom (show (⟨printedYonedaObject d ⟶[SSet.{u}] u₁, rsKan C _ _⟩ : KanCat.{u}) =
          fullRepKan b (printedYonedaObject d) by rw [hu₁]; rfl))).hom.app (op ⦋0⦌) g) =
        SimplicialComponents.homMk g ≫
          eqToHom (congrArg SimplicialComponents.of hu₀.symm) ≫
          SimplicialComponents.homMk f₀₁ ≫
          eqToHom (congrArg SimplicialComponents.of hu₁) := by
    rintro _ _ rfl rfl m f₀₁ hm
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change SimplicialComponents.homMk (m.hom.app (op ⦋0⦌) g) = _
    rw [hm g]
    exact (SimplicialComponents.homMk_comp g f₀₁).symm
  change SimplicialComponents.homMk _ ≫ eqToHom (rsComponentFunctor_obj_mk C b).symm =
    (SimplicialComponents.homMk g ≫ eqToHom (rsComponentFunctor_obj_mk C a).symm) ≫
      (rsComponentFunctor C).map (homMk e)
  rw [hcomp_tr (F.obj ⟨⟨0⟩⟩) (F.obj ⟨⟨1⟩⟩) hF0 hF1
    (simplicialNerveEdgeHom σ)
    ((eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit) hσ_hom,
    topUnit_edge_eq_rsComponentFunctor e]
  simp [Category.assoc]

/-- The sieve associated to `monoOfHomotopySieve S` is `S`. -/
theorem homotopySieveOfArrow_monoOfHomotopySieve {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    homotopySieveOfArrow (monoOfHomotopySieve S) (monoOfHomotopySieve_target S) = S := by
  ext x f
  obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  let G : C.HomotopyCategory ⥤ Type u :=
    printedYonedaHomotopyFunctor C ⋙ mapHomotopyCategory ev ⋙ spacesπ₀
  let H : C.HomotopyCategory ⥤ Type u :=
    rsComponentFunctor C ⋙ coyoneda.obj (op (SimplicialComponents.of (printedYonedaObject d)))
  have hVal (w : C _⦋0⦌) := printedYoneda_eval_vertex d w
  let φ (w : C _⦋0⦌) : G.obj (HomotopyCategory.mk w) ≃ H.obj (HomotopyCategory.mk w) :=
    (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal w))).trans
      ((SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm.trans
        (Iso.homCongr (Iso.refl _) (eqToIso (rsComponentFunctor_obj_mk C w).symm)))
  let φ' (z : C.HomotopyCategory) : G.obj z ≃ H.obj z :=
    (Equiv.cast (congrArg G.obj (HomotopyCategory.objEquiv.symm_apply_apply z).symm)).trans
      ((φ (HomotopyCategory.objEquiv z)).trans
        (Equiv.cast (congrArg H.obj (HomotopyCategory.objEquiv.symm_apply_apply z))))
  have hφ'_mk (w : C _⦋0⦌) (p : G.obj (HomotopyCategory.mk w)) :
      φ' (HomotopyCategory.mk w) p = φ w p := rfl
  have hcast_hom : ∀ {K₁ K₂ : KanCat.{u}} (hK : K₁ = K₂) (q : π₀ K₁.obj),
      Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hK) q =
        mapπ₀ (eqToHom hK).hom q := by
    rintro K _ rfl q; simp
  have hφ_eq (w : C _⦋0⦌) (q : G.obj (HomotopyCategory.mk w)) :
      φ w q = (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm
        (mapπ₀ (eqToHom (hVal w)).hom q) ≫ eqToHom (rsComponentFunctor_obj_mk C w).symm := by
    change 𝟙 _ ≫ (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm
      (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal w)) q) ≫
      eqToHom (rsComponentFunctor_obj_mk C w).symm = _
    rw [Category.id_comp, hcast_hom (hVal w) q]
  have hnat' : ∀ {x y : C.HomotopyCategory} (g : x ⟶ y) (p : G.obj x),
      φ' y (G.map g p) = H.map g (φ' x p) := by
    intro x y g
    induction g using SSet.HomotopyCategory.hom_rec with
    | comp g₁ g₂ ih₁ ih₂ =>
      intro p
      rw [Functor.map_comp, Functor.map_comp]
      exact (ih₂ _).trans (congrArg (H.map g₂) (ih₁ p))
    | homMk e =>
      rename_i a b
      intro p
      rw [hφ'_mk, hφ'_mk, hφ_eq a p, hφ_eq b]
      exact printedYoneda_eval_edge_naturality d a b e p
  have hnat {a b : C _⦋0⦌} (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
      (p : G.obj (HomotopyCategory.mk a)) :
      φ b (G.map g p) = H.map g (φ a p) :=
    hnat' g p
  obtain ⟨Y₀⟩ := nonempty_corepresentableBy_printedYonedaVertex d
  let Y : (mapHomotopyCategory ev ⋙ spacesπ₀).CorepresentableBy
      ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d)) := Y₀
  let α : SimplicialComponents.of (printedYonedaObject d) ⟶
      (rsComponentFunctor C).obj (HomotopyCategory.mk d) :=
    φ d (Y.homEquiv (𝟙 ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d))))
  have hY_nat (w : C _⦋0⦌) (g : HomotopyCategory.mk d ⟶ HomotopyCategory.mk w) :
      φ w (Y.homEquiv ((printedYonedaHomotopyFunctor C).map g)) =
        α ≫ (rsComponentFunctor C).map g := by
    have h1 : Y.homEquiv ((printedYonedaHomotopyFunctor C).map g) =
        G.map g (Y.homEquiv (𝟙 ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d)))) := by
      have hc := Y.homEquiv_comp ((printedYonedaHomotopyFunctor C).map g)
        (𝟙 ((printedYonedaHomotopyFunctor C).obj (HomotopyCategory.mk d)))
      rw [Category.id_comp] at hc
      exact hc
    rw [h1, hnat g]
    rfl
  let α' : SimplicialComponents.of (printedYonedaObject d) ⟶
      SimplicialComponents.of (printedYonedaObject d) :=
    α ≫ eqToHom (rsComponentFunctor_obj_mk C d)
  have hα'_iso : IsIso α' := by
    apply isIso_of_bijective_precomp
    obtain ⟨ffY⟩ := printedYonedaHomotopyFunctor_fullyFaithful C
    obtain ⟨ffR⟩ := rsComponentFunctor_fullyFaithful C
    let eEnd : (HomotopyCategory.mk d ⟶ HomotopyCategory.mk d) ≃
        (SimplicialComponents.of (printedYonedaObject d) ⟶
          SimplicialComponents.of (printedYonedaObject d)) :=
      (ffR.homEquiv).trans (Iso.homCongr (eqToIso (rsComponentFunctor_obj_mk C d))
        (eqToIso (rsComponentFunctor_obj_mk C d)))
    have hcomp_eq : (fun h ↦ α' ≫ h) ∘ eEnd =
        (Iso.homCongr (Iso.refl _) (eqToIso (rsComponentFunctor_obj_mk C d))) ∘
          (φ d) ∘ Y.homEquiv ∘ ffY.homEquiv := by
      funext g
      change α' ≫ eqToHom (rsComponentFunctor_obj_mk C d).symm ≫ (rsComponentFunctor C).map g ≫
          eqToHom (rsComponentFunctor_obj_mk C d) =
        𝟙 _ ≫ φ d (Y.homEquiv ((printedYonedaHomotopyFunctor C).map g)) ≫
          eqToHom (rsComponentFunctor_obj_mk C d)
      rw [hY_nat d g]
      simp [α', Category.assoc]
    have hbij_comp : Function.Bijective ((fun h ↦ α' ≫ h) ∘ eEnd) := by
      rw [hcomp_eq]
      exact (Iso.homCongr (Iso.refl _) (eqToIso (rsComponentFunctor_obj_mk C d))).bijective.comp
        ((φ d).bijective.comp (Y.homEquiv.bijective.comp ffY.homEquiv.bijective))
    exact (Function.Bijective.of_comp_iff (f := fun h ↦ α' ≫ h) eEnd.bijective).1 hbij_comp
  rw [mem_homotopySieveOfArrow_iff_π₀ _ _ d f Y]
  let u := monoOfHomotopySieve S
  let hu := monoOfHomotopySieve_target S
  let σ_u := SSet.yonedaEquiv (u ≫ ev)
  obtain ⟨h0, h1, hhom⟩ := monoOfHomotopySieve_eval_simplicialNerveEdgeHom S d
  let e_u : spaces.{u}.Edge (ev.app (op ⦋0⦌) (edgeSource u)) (ev.app (op ⦋0⦌) (printedYonedaVertex c)) :=
    Edge.mk σ_u (edge_δ_one (u ≫ ev)) ((edge_δ_zero (u ≫ ev)).trans (congrArg (ev.app (op ⦋0⦌)) hu))
  have hEdge_u (x : (mapHomotopyCategory ev ⋙ spacesπ₀).obj (HomotopyCategory.mk (edgeSource u))) :
      (mapHomotopyCategory ev ⋙ spacesπ₀).map
        (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) x =
        mapπ₀ (spacesHom e_u).hom x := by
    have hm : (mapHomotopyCategory ev).map
        (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) = homMk e_u := by
      rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk]
      have he' : ((edgeOfMap u).map ev).edge = e_u.edge := (SSet.yonedaEquiv_comp u ev).symm
      have hgen : ∀ {x₁ y₁ y₂ : presheaves C _⦋0⦌} (h : y₁ = y₂)
          (a : spaces.{u}.Edge (ev.app (op ⦋0⦌) x₁) (ev.app (op ⦋0⦌) y₁))
          (b : spaces.{u}.Edge (ev.app (op ⦋0⦌) x₁) (ev.app (op ⦋0⦌) y₂)),
          a.edge = b.edge →
          homMk a ≫ (mapHomotopyCategory ev).map (eqToHom (congrArg HomotopyCategory.mk h)) = homMk b := by
        rintro _ _ _ rfl a b hab
        rw [Edge.ext hab]; simp
      exact hgen hu ((edgeOfMap u).map ev) e_u he'
    exact (congrArg (fun g ↦ spacesπ₀.map g x) hm).trans (spacesπ₀_map_homMk e_u x)
  have hsp : spacesHom e_u ≫ eqToHom (hVal c) =
      eqToHom ((congrArg spaces.vertexEquiv e_u.src_eq.symm).trans h0) ≫
        ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) := by
    unfold spacesHom
    have hmid : simplicialNerveEdgeHom σ_u =
        eqToHom h0 ≫ ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) ≫ eqToHom h1.symm := by
      dsimp only [σ_u, u, ev]
      rw [← hhom]; simp
    change eqToHom _ ≫ simplicialNerveEdgeHom σ_u ≫ eqToHom _ ≫ eqToHom (hVal c) = _
    rw [hmid]
    simp
  have hrange (y : G.obj (HomotopyCategory.mk c)) :
      (∃ x, mapπ₀ (spacesHom e_u).hom x = y) ↔
        Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal c)) y ∈
          sieveComponentSet S (printedYonedaObject d) := by
    let : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c).KanComplex :=
      rsKan C (printedYonedaObject d) (printedYonedaObject c)
    have hcast_eq : Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal c)) y =
        mapπ₀ (eqToHom (hVal c)).hom y := by
      have hgen : ∀ {K₁ K₂ : KanCat.{u}} (hK : K₁ = K₂) (q : π₀ K₁.obj),
          Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hK) q = mapπ₀ (eqToHom hK).hom q := by
        rintro _ _ rfl _; simp
      exact hgen (hVal c) y
    rw [hcast_eq]
    exact range_mapπ₀_componentSubcomplex_ι (sieveComponentSet S (printedYonedaObject d))
      (spacesHom e_u) ((congrArg spaces.vertexEquiv e_u.src_eq.symm).trans h0) (hVal c) hsp y
  change (∃ x, (mapHomotopyCategory ev ⋙ spacesπ₀).map
      (homMk (edgeOfMap u) ≫ eqToHom (congrArg HomotopyCategory.mk hu)) x =
      Y.homEquiv ((printedYonedaHomotopyFunctor C).map f)) ↔ S.arrows f
  simp_rw [hEdge_u]
  refine (hrange (Y.homEquiv ((printedYonedaHomotopyFunctor C).map f))).trans ?_
  have hmem_iff (y : G.obj (HomotopyCategory.mk c)) :
      Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal c)) y ∈
        sieveComponentSet S (printedYonedaObject d) ↔
      (sieveInRS S).arrows (φ c y ≫ eqToHom (rsComponentFunctor_obj_mk C c)) := by
    have hEq : (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject c)).symm
          (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hVal c)) y) =
        φ c y ≫ eqToHom (rsComponentFunctor_obj_mk C c) := by
      change _ = (𝟙 _ ≫ (SimplicialComponents.homEquiv _ _).symm _ ≫
        eqToHom (rsComponentFunctor_obj_mk C c).symm) ≫ eqToHom (rsComponentFunctor_obj_mk C c)
      simp [Category.assoc]
    change (sieveInRS S).arrows _ ↔ _
    rw [hEq]
  rw [hmem_iff]
  rw [hY_nat c f]
  have hα_rew : α ≫ (rsComponentFunctor C).map f ≫ eqToHom (rsComponentFunctor_obj_mk C c) =
      α' ≫ eqToHom (rsComponentFunctor_obj_mk C d).symm ≫
        (rsComponentFunctor C).map f ≫ eqToHom (rsComponentFunctor_obj_mk C c) := by
    simp [α', Category.assoc]
  rw [Category.assoc, hα_rew, ← mem_sieveInRS_iff S d f]
  constructor
  · intro h
    have h' := (sieveInRS S).downward_closed h (inv α')
    simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using h'
  · intro h
    exact (sieveInRS S).downward_closed h α'

/-- The `ObjectSieve c` associated to `monoOfSieve R` is `R`. -/
theorem sieveOfArrow_monoOfSieve {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    (R : ObjectSieve c) :
    sieveOfArrow (monoOfSieve R) (monoOfSieve_target R) = R := by
  unfold sieveOfArrow monoOfSieve
  rw [homotopySieveOfArrow_monoOfHomotopySieve]
  exact (sieveEquivObjectSieve c).apply_symm_apply R

/-! ### HTT Proposition 6.2.2.5: Subobjects of representables vs sieves -/

/-- A monomorphism `u : U ↪ j(c)` in `presheaves C` into the representable presheaf `j(c)`. -/
structure RepresentableSubobject {C : SSet.{u}} (c : C _⦋0⦌) where
  arrow : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C
  target_eq : edgeTarget arrow = printedYonedaVertex c
  isMono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv arrow))

/-- Two monomorphisms `u₁, u₂` into `j(c)` are equivalent if they are isomorphic over `j(c)`
in the homotopy category of `presheaves C`. -/
@[expose] def representableSubobjectSetoid {C : SSet.{u}} (c : C _⦋0⦌) :
    Setoid (RepresentableSubobject c) where
  r u₁ u₂ :=
    ∃ e : HomotopyCategory.mk (edgeSource u₁.arrow) ≅ HomotopyCategory.mk (edgeSource u₂.arrow),
      e.hom ≫ homMk (edgeOfMap u₂.arrow) ≫ eqToHom (congrArg HomotopyCategory.mk u₂.target_eq) =
        homMk (edgeOfMap u₁.arrow) ≫ eqToHom (congrArg HomotopyCategory.mk u₁.target_eq)
  iseqv :=
    ⟨fun u ↦ ⟨Iso.refl _, by simp⟩,
     fun ⟨e, he⟩ ↦ ⟨e.symm, by rw [Iso.symm_hom, ← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]⟩,
     fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, Category.assoc, he₂, he₁]⟩⟩

/-- Equivalence classes of monomorphisms into `j(c)` in `presheaves C`. -/
abbrev RepresentableSubobjectClasses {C : SSet.{u}} (c : C _⦋0⦌) :=
  Quotient (representableSubobjectSetoid c)

/-- The equivalence class of a monomorphism into `j(c)`. -/
@[expose] def representableSubobjectClass {C : SSet.{u}} {c : C _⦋0⦌} (u : RepresentableSubobject c) :
    RepresentableSubobjectClasses c :=
  Quotient.mk _ u

theorem homotopySieveOfArrow_eq_of_representableSubobject_equiv {C : SSet.{u}} {c : C _⦋0⦌}
    {u₁ u₂ : RepresentableSubobject c} (h : (representableSubobjectSetoid c).r u₁ u₂) :
    homotopySieveOfArrow u₁.arrow u₁.target_eq = homotopySieveOfArrow u₂.arrow u₂.target_eq := by
  obtain ⟨e, he⟩ := h
  ext x f
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ≫ e.hom, ?_⟩
    rw [Category.assoc, he, hg]
  · rintro ⟨g, hg⟩
    refine ⟨g ≫ e.inv, ?_⟩
    rw [Category.assoc, ← he, e.inv_hom_id_assoc, hg]

theorem representableSubobject_equiv_of_homotopySieve_eq {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {u₁ u₂ : RepresentableSubobject c}
    (h : homotopySieveOfArrow u₁.arrow u₁.target_eq = homotopySieveOfArrow u₂.arrow u₂.target_eq) :
    (representableSubobjectSetoid c).r u₁ u₂ := by
  have hcart := presheaves_arrowTarget_isCartesianFibration C
  let y : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (presheaves C) :=
    SSet.yonedaEquiv.symm ((arrowVertexEquiv (presheaves C)).symm u₂.arrow)
  have hy : y ≫ arrowEndpoint (presheaves C) 1 = stdSimplex.δ (0 : Fin 2) ≫ u₁.arrow := by
    apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv (y ≫ arrowEndpoint (presheaves C) 1) = edgeTarget u₂.arrow := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      rfl
    have hR : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u₁.arrow) = edgeTarget u₁.arrow := by
      rw [SSet.yonedaEquiv_comp]
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 :=
        stdSimplex.obj₀Equiv.injective rfl
      rw [hδ]
    rw [hL, hR, u₁.target_eq, u₂.target_eq]
  obtain ⟨f', hf'0, hf'p, hf'cart⟩ := hcart.2 u₁.arrow y hy
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C := uncurry f'
  have hs : IsPullbackSquare s := (isCartesianEdge_arrowTarget_iff_isPullbackSquare f').1 hf'cart
  have hRight : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s = u₂.arrow := by
    have : stdSimplex.δ (0 : Fin 2) ≫ f' = y := hf'0
    have h1 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (presheaves C) ↦
      arrowVertexEquiv (presheaves C) (SSet.yonedaEquiv g)) this
    rw [arrowVertexEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    simpa only [stdSimplex.δ_zero_eq_const, SSet.comp_const, s] using h1
  have hBot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s = u₁.arrow := by
    have h1 : f' ≫ arrowEndpoint (presheaves C) 1 = u₁.arrow := hf'p
    have hcyl : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ uncurry f' =
        f' ≫ arrowEndpoint (presheaves C) 1 := by
      rw [hcyl]
      simpa only [s, curry_uncurry] using
        (LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s).symm
    exact h2.trans h1
  let p₁ := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s
  let p₂ := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s
  have hp₁ : IsEquivalenceEdge p₁ :=
    isEquivalenceEdge_pullback_left_of_sieve_le u₁.target_eq u₂.target_eq u₂.isMono h.le hs hBot hRight
  have hs_swap : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ s) :=
    (isPullbackSquare_swap s).2 hs
  have hbraid {A B C : SSet.{u + 1}} (a : C ⟶ A) (b : C ⟶ B) :
      lift a b ≫ (β_ A B).hom = lift b a := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hp₂ : IsEquivalenceEdge p₂ := by
    have hBot' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ s) = u₂.arrow := by
      rw [← Category.assoc, hbraid]; exact hRight
    have hRight' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ s) = u₁.arrow := by
      rw [← Category.assoc, hbraid]; exact hBot
    have hLeft' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ s) = p₂ := by
      rw [← Category.assoc, hbraid]
    rw [← hLeft']
    exact isEquivalenceEdge_pullback_left_of_sieve_le u₂.target_eq u₁.target_eq u₁.isMono
      h.symm.le hs_swap hBot' hRight'
  have hx_eq : edgeSource p₁ = edgeSource p₂ := by
    dsimp only [p₁, p₂, edgeSource]; change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
  have ha_eq : edgeTarget p₁ = edgeSource u₁.arrow := by
    dsimp only [p₁, edgeTarget, edgeSource]; rw [← hBot]
    change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
  have hb_eq : edgeTarget p₂ = edgeSource u₂.arrow := by
    dsimp only [p₂, edgeTarget, edgeSource]; rw [← hRight]
    change (s.app (op ⦋0⦌)) (_, _) = (s.app (op ⦋0⦌)) (_, _); rfl
  let ea : (presheaves C).Edge (edgeSource p₁) (edgeSource u₁.arrow) :=
    Edge.mk (SSet.yonedaEquiv p₁) (edge_δ_one p₁) ((edge_δ_zero p₁).trans ha_eq)
  let eb : (presheaves C).Edge (edgeSource p₁) (edgeSource u₂.arrow) :=
    Edge.mk (SSet.yonedaEquiv p₂) ((edge_δ_one p₂).trans hx_eq.symm) ((edge_δ_zero p₂).trans hb_eq)
  let eac : (presheaves C).Edge (edgeSource u₁.arrow) (printedYonedaVertex c) :=
    Edge.mk (SSet.yonedaEquiv u₁.arrow) (edge_δ_one u₁.arrow) ((edge_δ_zero u₁.arrow).trans u₁.target_eq)
  let ebc : (presheaves C).Edge (edgeSource u₂.arrow) (printedYonedaVertex c) :=
    Edge.mk (SSet.yonedaEquiv u₂.arrow) (edge_δ_one u₂.arrow) ((edge_δ_zero u₂.arrow).trans u₂.target_eq)
  have hcomm : homMk ea ≫ homMk eac = homMk eb ≫ homMk ebc :=
    homMk_comp_eq_of_square (SSet.yonedaEquiv.symm_apply_apply p₁)
      (SSet.yonedaEquiv.symm_apply_apply p₂)
      (by rw [hBot]; exact SSet.yonedaEquiv.symm_apply_apply u₁.arrow)
      (by rw [hRight]; exact SSet.yonedaEquiv.symm_apply_apply u₂.arrow)
  have hIsoA : IsIso (homMk ea) := by
    have : homMk ea = eqToHom (congrArg HomotopyCategory.mk (edge_δ_one p₁).symm) ≫
        homMk (Edge.mk' (SSet.yonedaEquiv p₁)) ≫
        eqToHom (congrArg HomotopyCategory.mk ((edge_δ_zero p₁).trans ha_eq)) := by
      have hgen : ∀ {x x' y y' : presheaves C _⦋0⦌} (hx : x' = x) (hy : y = y')
          (a : (presheaves C).Edge x y) (b : (presheaves C).Edge x' y'),
          a.edge = b.edge →
          homMk b = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk a ≫
            eqToHom (congrArg HomotopyCategory.mk hy) := by
        rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
      exact hgen (edge_δ_one p₁).symm ((edge_δ_zero p₁).trans ha_eq)
        (Edge.mk' (SSet.yonedaEquiv p₁)) ea rfl
    rw [this]
    have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv p₁))) := hp₁
    infer_instance
  have hIsoB : IsIso (homMk eb) := by
    have : homMk eb = eqToHom (congrArg HomotopyCategory.mk ((edge_δ_one p₂).trans hx_eq.symm).symm) ≫
        homMk (Edge.mk' (SSet.yonedaEquiv p₂)) ≫
        eqToHom (congrArg HomotopyCategory.mk ((edge_δ_zero p₂).trans hb_eq)) := by
      have hgen : ∀ {x x' y y' : presheaves C _⦋0⦌} (hx : x' = x) (hy : y = y')
          (a : (presheaves C).Edge x y) (b : (presheaves C).Edge x' y'),
          a.edge = b.edge →
          homMk b = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk a ≫
            eqToHom (congrArg HomotopyCategory.mk hy) := by
        rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
      exact hgen ((edge_δ_one p₂).trans hx_eq.symm).symm ((edge_δ_zero p₂).trans hb_eq)
        (Edge.mk' (SSet.yonedaEquiv p₂)) eb rfl
    rw [this]
    have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv p₂))) := hp₂
    infer_instance
  refine ⟨(asIso (homMk ea)).symm ≪≫ asIso (homMk eb), ?_⟩
  have heac : homMk eac = homMk (edgeOfMap u₁.arrow) ≫ eqToHom (congrArg HomotopyCategory.mk u₁.target_eq) := by
    have hgen : ∀ {x y y' : presheaves C _⦋0⦌} (h : y = y')
        (a : (presheaves C).Edge x y) (b : (presheaves C).Edge x y'),
        a.edge = b.edge → homMk b = homMk a ≫ eqToHom (congrArg HomotopyCategory.mk h) := by
      rintro _ _ _ rfl a b hab; rw [Edge.ext hab]; simp
    exact hgen u₁.target_eq (edgeOfMap u₁.arrow) eac rfl
  have hebc : homMk ebc = homMk (edgeOfMap u₂.arrow) ≫ eqToHom (congrArg HomotopyCategory.mk u₂.target_eq) := by
    have hgen : ∀ {x y y' : presheaves C _⦋0⦌} (h : y = y')
        (a : (presheaves C).Edge x y) (b : (presheaves C).Edge x y'),
        a.edge = b.edge → homMk b = homMk a ≫ eqToHom (congrArg HomotopyCategory.mk h) := by
      rintro _ _ _ rfl a b hab; rw [Edge.ext hab]; simp
    exact hgen u₂.target_eq (edgeOfMap u₂.arrow) ebc rfl
  rw [← heac, ← hebc]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, ← hcomm,
    IsIso.inv_hom_id_assoc]

/-- **HTT Proposition 6.2.2.5.** For a small ∞-category `C` and object `c : C _⦋0⦌`,
there is a bijective correspondence between equivalence classes of monomorphisms
`U ↪ j(c)` in `presheaves C` and sieves on `c`. -/
@[expose] def representableSubobjectClassesEquivSieve {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    RepresentableSubobjectClasses c ≃ ObjectSieve c where
  toFun := Quotient.lift (fun u ↦ sieveOfArrow u.arrow u.target_eq)
    (fun _ _ h ↦ by
      unfold sieveOfArrow
      rw [homotopySieveOfArrow_eq_of_representableSubobject_equiv h])
  invFun R := representableSubobjectClass
    ⟨monoOfSieve R, monoOfSieve_target R, isMonomorphism_monoOfSieve R⟩
  left_inv q := Quotient.inductionOn q fun u ↦ Quotient.sound
    (representableSubobject_equiv_of_homotopySieve_eq (by
      change homotopySieveOfArrow (monoOfSieve (sieveOfArrow u.arrow u.target_eq)) _ = _
      unfold monoOfSieve sieveOfArrow
      rw [homotopySieveOfArrow_monoOfHomotopySieve, OrderIso.symm_apply_apply]))
  right_inv R := sieveOfArrow_monoOfSieve R

theorem representableSubobjectClassesEquivSieve_apply {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} (u : RepresentableSubobject c) :
    representableSubobjectClassesEquivSieve c (representableSubobjectClass u) =
      sieveOfArrow u.arrow u.target_eq :=
  rfl

theorem representableSubobjectClassesEquivSieve_symm_apply {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} (R : ObjectSieve c) :
    (representableSubobjectClassesEquivSieve c).symm R =
      representableSubobjectClass
        ⟨monoOfSieve R, monoOfSieve_target R, isMonomorphism_monoOfSieve R⟩ :=
  rfl

/-! ### Section 4: Path-component comparisons for discrete-sheaf locality tests -/

/-- For any simplicial set `A`, vertex `d`, and edge `f : Δ[1] ⟶ A`, the map on `π₀` induced
by `printedYonedaEdge f ≫ evalAtVertex (printedYonedaEvaluationVertex d) spaces` is bijective if
and only if postcomposition by `homMk (edgeOfMap f)` is bijective on `Hom_{hA}(d, -)`. -/
theorem bijective_mapπ₀_printedYoneda_eval_edge_iff {A : SSet.{u}} (d : A _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ A) :
    Function.Bijective (mapπ₀ (spacesHom (Edge.mk' (SSet.yonedaEquiv
      (printedYonedaEdge f ≫
        (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
          presheaves A ⟶ spaces.{u}))))).hom) ↔
    Function.Bijective (fun g : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (edgeSource f) ↦
      g ≫ homMk (edgeOfMap f)) := by
  let ev : presheaves A ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
  let e_f := edgeOfMap f
  let e_ev : spaces.{u}.Edge (ev.app (op ⦋0⦌) (printedYonedaVertex (edgeSource f)))
      (ev.app (op ⦋0⦌) (printedYonedaVertex (edgeTarget f))) :=
    (Edge.mk (ULift.up.{u + 1} e_f.edge) (congrArg ULift.up e_f.src_eq)
      (congrArg ULift.up e_f.tgt_eq)).map (printedYonedaEmbedding A ≫ ev)
  let e_mk := Edge.mk' (SSet.yonedaEquiv (printedYonedaEdge f ≫ ev))
  have hedge : e_mk.edge = e_ev.edge := by
    change SSet.yonedaEquiv (printedYonedaEdge f ≫ ev) =
      (printedYonedaEmbedding A ≫ ev).app (op ⦋1⦌) (ULift.up.{u + 1} (SSet.yonedaEquiv f))
    rw [SSet.yonedaEquiv_comp]
    have hpy : SSet.yonedaEquiv (printedYonedaEdge f) =
        (printedYonedaEmbedding A).app (op ⦋1⦌) (ULift.up.{u + 1} (SSet.yonedaEquiv f)) := by
      unfold printedYonedaEdge
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [hpy]
    rfl
  have hbij_edge : Function.Bijective (mapπ₀ (spacesHom e_mk).hom) ↔
      Function.Bijective (mapπ₀ (spacesHom e_ev).hom) := by
    have hgen : ∀ {x₁ y₁ x₂ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (a : spaces.{u}.Edge x₁ y₁) (b : spaces.{u}.Edge x₂ y₂), a.edge = b.edge →
        (Function.Bijective (mapπ₀ (spacesHom a).hom) ↔
          Function.Bijective (mapπ₀ (spacesHom b).hom)) := by
      rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]
    exact hgen ((edge_δ_one (printedYonedaEdge f ≫ ev)).trans rfl)
      ((edge_δ_zero (printedYonedaEdge f ≫ ev)).trans rfl) e_mk e_ev hedge
  rw [hbij_edge]
  let ψ (w : A _⦋0⦌) :
      π₀ (spaces.vertexEquiv (ev.app (op ⦋0⦌) (printedYonedaVertex w))).obj ≃
        (SimplicialComponents.of (printedYonedaObject d) ⟶
          (rsComponentFunctor A).obj (HomotopyCategory.mk w)) :=
    (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (printedYoneda_eval_vertex d w))).trans
      ((SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm.trans
        (Iso.homCongr (Iso.refl _) (eqToIso (rsComponentFunctor_obj_mk A w).symm)))
  have hcast_hom : ∀ {K₁ K₂ : KanCat.{u}} (hK : K₁ = K₂) (q : π₀ K₁.obj),
      Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hK) q = mapπ₀ (eqToHom hK).hom q := by
    rintro _ _ rfl _; simp
  have hsq : (fun h ↦ h ≫ (rsComponentFunctor A).map (homMk e_f)) ∘ ψ (edgeSource f) =
      ψ (edgeTarget f) ∘ mapπ₀ (spacesHom e_ev).hom := by
    funext p
    have hnat := printedYoneda_eval_edge_naturality d (edgeSource f) (edgeTarget f) e_f p
    have hG : (printedYonedaHomotopyFunctor A ⋙ mapHomotopyCategory ev ⋙ spacesπ₀).map (homMk e_f) p =
        mapπ₀ (spacesHom e_ev).hom p := by
      have h1 : (printedYonedaHomotopyFunctor A ⋙ mapHomotopyCategory ev).map (homMk e_f) =
          homMk e_ev := by
        change (mapHomotopyCategory ev).map ((mapHomotopyCategory (printedYonedaEmbedding A)).map
          ((uliftHomotopyCategoryFunctor A).map (homMk e_f))) = homMk e_ev
        rw [uliftHomotopyCategoryFunctor_map_homMk, SSet.mapHomotopyCategory_map_homMk,
          SSet.mapHomotopyCategory_map_homMk]
        rfl
      exact (congrArg (fun (g : HomotopyCategory.mk (ev.app (op ⦋0⦌) (printedYonedaVertex (edgeSource f))) ⟶
          HomotopyCategory.mk (ev.app (op ⦋0⦌) (printedYonedaVertex (edgeTarget f)))) ↦
          spacesπ₀.map g p) h1).trans (spacesπ₀_map_homMk e_ev p)
    rw [hG] at hnat
    have hψ (w : A _⦋0⦌) (q) :
        ψ w q = (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm
          (mapπ₀ (eqToHom (printedYoneda_eval_vertex d w)).hom q) ≫
          eqToHom (rsComponentFunctor_obj_mk A w).symm := by
      change 𝟙 _ ≫ (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject w)).symm
          (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (printedYoneda_eval_vertex d w)) q) ≫
          (eqToIso (rsComponentFunctor_obj_mk A w).symm).hom = _
      rw [Category.id_comp, hcast_hom (printedYoneda_eval_vertex d w) q]
      rfl
    simp only [Function.comp_apply, hψ]
    exact hnat.symm
  obtain ⟨ff⟩ := rsComponentFunctor_fullyFaithful A
  let χ (w : A _⦋0⦌) :
      (HomotopyCategory.mk d ⟶ HomotopyCategory.mk w) ≃
        (SimplicialComponents.of (printedYonedaObject d) ⟶
          (rsComponentFunctor A).obj (HomotopyCategory.mk w)) :=
    ff.homEquiv.trans (Iso.homCongr (eqToIso (rsComponentFunctor_obj_mk A d)) (Iso.refl _))
  have hsq2 : (fun h ↦ h ≫ (rsComponentFunctor A).map (homMk e_f)) ∘ χ (edgeSource f) =
      χ (edgeTarget f) ∘ (fun g ↦ g ≫ homMk e_f) := by
    funext g
    change (eqToHom (rsComponentFunctor_obj_mk A d).symm ≫ (rsComponentFunctor A).map g ≫ 𝟙 _) ≫
        (rsComponentFunctor A).map (homMk e_f) =
      eqToHom (rsComponentFunctor_obj_mk A d).symm ≫ (rsComponentFunctor A).map (g ≫ homMk e_f) ≫ 𝟙 _
    rw [Functor.map_comp]; simp [Category.assoc]
  have h1 : Function.Bijective (mapπ₀ (spacesHom e_ev).hom) ↔
      Function.Bijective (fun h : SimplicialComponents.of (printedYonedaObject d) ⟶
        (rsComponentFunctor A).obj (HomotopyCategory.mk (edgeSource f)) ↦
          h ≫ (rsComponentFunctor A).map (homMk e_f)) := by
    rw [← Function.Bijective.of_comp_iff' (ψ (edgeTarget f)).bijective, ← hsq,
      Function.Bijective.of_comp_iff _ (ψ (edgeSource f)).bijective]
  have h2 : Function.Bijective (fun g : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (edgeSource f) ↦
        g ≫ homMk e_f) ↔
      Function.Bijective (fun h : SimplicialComponents.of (printedYonedaObject d) ⟶
        (rsComponentFunctor A).obj (HomotopyCategory.mk (edgeSource f)) ↦
          h ≫ (rsComponentFunctor A).map (homMk e_f)) := by
    rw [← Function.Bijective.of_comp_iff' (χ (edgeTarget f)).bijective, ← hsq2,
      Function.Bijective.of_comp_iff _ (χ (edgeSource f)).bijective]
  exact h1.trans h2.symm

private theorem injective_mapπ₀_componentSubcomplex_ι {Y : SSet.{u}} [Y.KanComplex]
    (P : Set (π₀ Y)) :
    Function.Injective (mapπ₀ (componentSubcomplex Y P).ι) := by
  let Z : SSet.{u} := componentSubcomplex Y P
  have hlift : ∀ {z : Y _⦋0⦌}, π₀.mk z ∈ P →
      ∃ w : Z _⦋0⦌, w.val = z := by
    intro z hz
    refine ⟨⟨z, fun i ↦ ?_⟩, rfl⟩
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [hc, op_id, CategoryTheory.Functor.map_id]
    exact hz
  have hmem_of_sub : ∀ (w : Z _⦋0⦌), π₀.mk w.val ∈ P := by
    intro w
    have hw := w.property 0
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [hc, op_id, CategoryTheory.Functor.map_id] at hw
    exact hw
  have hgen : ∀ {u v : Y _⦋0⦌},
      Relation.EqvGen (fun a b : Y _⦋0⦌ ↦ Nonempty (Y.Edge a b)) u v →
      ∀ (x y : Z _⦋0⦌), x.val = u → y.val = v →
      Relation.EqvGen (fun a b : Z _⦋0⦌ ↦ Nonempty (Z.Edge a b)) x y := by
    intro u v huv
    induction huv with
    | refl _ =>
      intro x y hx hy
      rw [Subtype.ext (hx.trans hy.symm)]
      exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
      intro x y hx hy
      exact Relation.EqvGen.symm _ _ (ih y x hy hx)
    | trans a b c hab hbc ih₁ ih₂ =>
      intro x y hx hy
      have hba : π₀.mk b = π₀.mk a := ((π₀.mk_eq_mk_iff a b).2 hab).symm
      have hbP : π₀.mk b ∈ P := by
        rw [hba, ← hx]
        exact hmem_of_sub x
      obtain ⟨w, hw⟩ := hlift hbP
      exact Relation.EqvGen.trans _ w _ (ih₁ x w hx hw) (ih₂ w y hw hy)
    | rel u v h =>
      intro x y hx hy
      obtain ⟨e⟩ := h
      have hmem : ∀ i : Fin 2, π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e.edge) ∈ P := by
        intro i
        fin_cases i
        · have h0 : Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨0, by decide⟩).op e.edge = u := by
            have : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨0, by decide⟩ = SimplexCategory.δ (1 : Fin 2) := by
              ext k; fin_cases k; rfl
            rw [this]; exact e.src_eq
          dsimp only; rw [h0, ← hx]; exact hmem_of_sub x
        · have h1 : Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨1, by decide⟩).op e.edge = v := by
            have : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨1, by decide⟩ = SimplexCategory.δ (0 : Fin 2) := by
              ext k; fin_cases k; rfl
            rw [this]; exact e.tgt_eq
          dsimp only; rw [h1, ← hy]; exact hmem_of_sub y
      exact Relation.EqvGen.rel _ _
        ⟨Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext (e.src_eq.trans hx.symm))
          (Subtype.ext (e.tgt_eq.trans hy.symm))⟩
  intro a b hab
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  rw [mapπ₀_mk, mapπ₀_mk, π₀.mk_eq_mk_iff] at hab
  exact (π₀.mk_eq_mk_iff x y).2 (hgen hab x y rfl rfl)

private theorem sieveEdge_simplicialNerveEdgeHom_props {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (F : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory C) :
    let Fop : cosimplicialThickening.obj ⦋1⦌ ⟶ O (realizationSingularCategory C) :=
      (reversedNerveIso (realizationSingularCategory C)).hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm F)
    let fF := thickeningFunctorHom
      (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C)) F thickenedIntervalPath
    let σb : spaces.{u} _⦋1⦌ :=
      (SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).comp SSet.{u}
        (sieveArrowEnrichedFunctor S)
    let σa : spaces.{u} _⦋1⦌ :=
      (SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)))).comp SSet.{u}
        (sieveArrowEnrichedFunctor S)
    (∀ (h : (F.obj ⟨⟨1⟩⟩ ⟶[SSet.{u}] printedYonedaObject c) _⦋0⦌),
      (simplicialNerveEdgeHom σb).hom.app (op ⦋0⦌) h =
        (eComp SSet.{u} (F.obj ⟨⟨0⟩⟩) (F.obj ⟨⟨1⟩⟩) (printedYonedaObject c)).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit, h)) ∧
    ((simplicialNerveEdgeHom σa : sieveSubKan S (F.obj ⟨⟨1⟩⟩) ⟶ sieveSubKan S (F.obj ⟨⟨0⟩⟩)) ≫
        ObjectProperty.homMk (sieveSubIncl S (F.obj ⟨⟨0⟩⟩)) =
      ObjectProperty.homMk (sieveSubIncl S (F.obj ⟨⟨1⟩⟩)) ≫
        (simplicialNerveEdgeHom σb : fullRepKan c (F.obj ⟨⟨1⟩⟩) ⟶ fullRepKan c (F.obj ⟨⟨0⟩⟩))) := by
  intro Fop fF σb σa
  have hFop_path : (Fop.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit) =
      (eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit := by
    have hsub : Subsingleton (((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌) := by
      have hpath : Subsingleton ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) := by
        refine ⟨fun p q ↦ SimplicialThickening.hom_ext _ _ p q fun t ↦ ?_⟩
        have hmem (r : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) : t ∈ r.I := by
          obtain ⟨t⟩ := t
          fin_cases t
          · exact r.left
          · exact r.right
        exact iff_of_true (hmem p) (hmem q)
      exact ⟨fun p q ↦ CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
        fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    have h1 := eHomEquiv_thickeningFunctorHom
      (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C)) F thickenedIntervalPath
    have h2 : (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit) =
        (eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) PUnit.unit).symm
    change (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        (((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit)) = _
    rw [@Subsingleton.elim _ hsub
      (((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit))
      ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit)]
    exact h2
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : eHomEquiv SSet.{u} (simplicialNerveEdgeHom σb) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ σb.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom σb thickenedIntervalPath
    have h2 := congrArg (fun k : 𝟙_ SSet.{u} ⟶ (σb.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σb.obj ⟨⟨1⟩⟩) ↦
      ((ihom.ev (σb.obj ⟨⟨0⟩⟩).obj).app (σb.obj ⟨⟨1⟩⟩).obj).app (op ⦋0⦌) (h, k.app (op ⦋0⦌) PUnit.unit)) h1
    have hL : ((ihom.ev (σb.obj ⟨⟨0⟩⟩).obj).app (σb.obj ⟨⟨1⟩⟩).obj).app (op ⦋0⦌)
        (h, (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σb)).app (op ⦋0⦌) PUnit.unit) =
        (simplicialNerveEdgeHom σb).hom.app (op ⦋0⦌) h := rfl
    rw [hL] at h2
    rw [h2]
    refine (eval_curry (sieveArrowAction S (Fop.obj ⟨⟨0⟩⟩, ULift.up 1)
        (Fop.obj ⟨⟨1⟩⟩, ULift.up 1)) h _).trans ?_
    have hval := sieveArrowAction_val S (Fop.obj ⟨⟨0⟩⟩, ULift.up 1) (Fop.obj ⟨⟨1⟩⟩, ULift.up 1)
      (op ⦋0⦌) h (((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit))
    refine hval.trans ?_
    rw [show ((((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit))).1 =
        (Fop.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} thickenedIntervalPath).app (op ⦋0⦌) PUnit.unit) from rfl,
      hFop_path]
    rfl
  · apply ObjectProperty.hom_ext; apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro z
    have h1a : eHomEquiv SSet.{u} (simplicialNerveEdgeHom σa) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ σa.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom σa thickenedIntervalPath
    have h1b : eHomEquiv SSet.{u} (simplicialNerveEdgeHom σb) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ σb.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom σb thickenedIntervalPath
    have h2a := congrArg (fun k : 𝟙_ SSet.{u} ⟶ (σa.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σa.obj ⟨⟨1⟩⟩) ↦
      (((ihom.ev (σa.obj ⟨⟨0⟩⟩).obj).app (σa.obj ⟨⟨1⟩⟩).obj).app d' (z, k.app d' PUnit.unit)).val) h1a
    have h2b := congrArg (fun k : 𝟙_ SSet.{u} ⟶ (σb.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σb.obj ⟨⟨1⟩⟩) ↦
      ((ihom.ev (σb.obj ⟨⟨0⟩⟩).obj).app (σb.obj ⟨⟨1⟩⟩).obj).app d' (z.val, k.app d' PUnit.unit)) h1b
    have hLa : (((ihom.ev (σa.obj ⟨⟨0⟩⟩).obj).app (σa.obj ⟨⟨1⟩⟩).obj).app d'
        (z, (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σa)).app d' PUnit.unit)).val =
        ((simplicialNerveEdgeHom σa).hom.app d' z).val := rfl
    have hLb : ((ihom.ev (σb.obj ⟨⟨0⟩⟩).obj).app (σb.obj ⟨⟨1⟩⟩).obj).app d'
        (z.val, (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σb)).app d' PUnit.unit) =
        (simplicialNerveEdgeHom σb).hom.app d' z.val := rfl
    rw [hLa] at h2a; rw [hLb] at h2b
    change ((simplicialNerveEdgeHom σa).hom.app d' z).val = (simplicialNerveEdgeHom σb).hom.app d' z.val
    rw [h2a, h2b]
    have heva := congrArg Subtype.val (eval_curry (sieveArrowAction S (Fop.obj ⟨⟨0⟩⟩, ULift.up 0)
        (Fop.obj ⟨⟨1⟩⟩, ULift.up 0)) z (((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d'
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app d' PUnit.unit)))
    have hevb := eval_curry (sieveArrowAction S (Fop.obj ⟨⟨0⟩⟩, ULift.up 1)
        (Fop.obj ⟨⟨1⟩⟩, ULift.up 1)) z.val (((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d'
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app d' PUnit.unit))
    have hvala := sieveArrowAction_val S (Fop.obj ⟨⟨0⟩⟩, ULift.up 0) (Fop.obj ⟨⟨1⟩⟩, ULift.up 0) d' z
      (((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d'
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app d' PUnit.unit))
    have hvalb := sieveArrowAction_val S (Fop.obj ⟨⟨0⟩⟩, ULift.up 1) (Fop.obj ⟨⟨1⟩⟩, ULift.up 1) d' z.val
      (((SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d'
        ((eHomEquiv SSet.{u} thickenedIntervalPath).app d' PUnit.unit))
    exact (heva.trans hvala).trans (hevb.trans hvalb).symm

/-- Natural identification of the path components of `U_S` (`edgeSource (monoOfHomotopySieve S)`)
and `j(c)` (`edgeTarget (monoOfHomotopySieve S)`) with the sieve `S` and the representable
functor `hC(-, c)`. -/
theorem monoOfHomotopySieve_piZero_equiv {C : SSet.{u}} {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    let u := monoOfHomotopySieve S
    let a : SSet.uliftFunctor.obj C.op ⟶ spaces.{u} :=
      (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u}).symm (edgeSource u)
    let b : SSet.uliftFunctor.obj C.op ⟶ spaces.{u} :=
      (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u}).symm (edgeTarget u)
    ∃ (eSrc : ∀ d : C _⦋0⦌,
        π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
          { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f })
      (eTgt : ∀ d : C _⦋0⦌,
        π₀ (spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
          (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c)),
      (∀ d x,
        eTgt d (spacesπ₀.map (homMk (((edgeOfMap u).map
            (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
              presheaves C ⟶ spaces.{u})).ofEq
          (by
            change (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
                (edgeSource u) = a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)
            rw [← (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u}).apply_symm_apply
              (edgeSource u)]
            rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
              (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u} a),
              ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
            have hunc : uncurry (SSet.yonedaEquiv.symm
                (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u} a)) =
                fst _ _ ≫ a := by
              have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              simpa only [h0, Category.id_comp] using uncurry_functionSpaceDiagramPoint a (Δ[0] : SSet.{u + 1})
            rw [hunc, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const])
          (by
            change (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
                (edgeTarget u) = b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)
            rw [← (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u}).apply_symm_apply
              (edgeTarget u)]
            rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
              (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u} b),
              ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
            have hunc : uncurry (SSet.yonedaEquiv.symm
                (functionSpaceVertexEquiv (SSet.uliftFunctor.obj C.op) spaces.{u} b)) =
                fst _ _ ≫ b := by
              have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              simpa only [h0, Category.id_comp] using uncurry_functionSpaceDiagramPoint b (Δ[0] : SSet.{u + 1})
            rw [hunc, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]))) x) =
        (eSrc d x).val) ∧
      (∀ {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
        (e : (SSet.uliftFunctor.obj C.op).Edge (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁)),
        e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge) →
        (∀ x, (eSrc d₁ (spacesπ₀.map (homMk (e.map a)) x)).val = homMk g ≫ (eSrc d₂ x).val) ∧
        (∀ y, eTgt d₁ (spacesπ₀.map (homMk (e.map b)) y) = homMk g ≫ eTgt d₂ y)) := by
  intro u a b
  obtain ⟨ff⟩ := rsComponentFunctor_fullyFaithful C
  have hunc_pt (f : UL.obj C.op ⟶ spaces.{u}) :
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u} f)) =
        fst _ _ ≫ f := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u + 1})
  have heval_pt (f : UL.obj C.op ⟶ spaces.{u}) (x : (UL.obj C.op) _⦋0⦌) :
      (evalAtVertex x spaces.{u}).app (op ⦋0⦌) (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u} f) =
        f.app (op ⦋0⦌) x := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv _ _ f),
      ← SSet.yonedaEquiv_comp, comp_evalAtVertex, hunc_pt,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  have ha_eq : a = lift (𝟙 (UL.obj C.op)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sieveArrowUncurry S := by
    apply (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [hunc_pt]
    have hδ1 : (SSet.yonedaEquiv.symm (edgeSource u) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (UL.obj C.op)).obj spaces.{u}) =
        stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry (sieveArrowUncurry S) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective rfl
      rw [hδ]
      rfl
    rw [hδ1, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hb_eq : b = lift (𝟙 (UL.obj C.op)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sieveArrowUncurry S := by
    apply (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [hunc_pt]
    have hδ0 : (SSet.yonedaEquiv.symm (edgeTarget u) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (UL.obj C.op)).obj spaces.{u}) =
        stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry (sieveArrowUncurry S) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective rfl
      rw [hδ]
      rfl
    rw [hδ0, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have ha_val (d : C _⦋0⦌) :
      spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)) =
        sieveSubKan S (printedYonedaObject d) := by
    have h1 := (heval_pt a (printedYonedaEvaluationVertex d)).symm.trans
      (congrArg ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
        presheaves C ⟶ spaces.{u}).app (op ⦋0⦌))
        ((functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).apply_symm_apply (edgeSource u)))
    have hσ := monoOfHomotopySieve_eval_simplicialNerveEdgeHom S d
    obtain ⟨h0, _, _⟩ := hσ
    let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
    have hsrc : spaces.{u}.δ 1 (SSet.yonedaEquiv (u ≫ ev)) = a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) :=
      (edge_δ_one (u ≫ ev)).trans h1.symm
    rw [← hsrc]
    exact h0
  have hb_val (d : C _⦋0⦌) :
      spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)) =
        fullRepKan c (printedYonedaObject d) := by
    have h1 := (heval_pt b (printedYonedaEvaluationVertex d)).symm.trans
      (congrArg ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
        presheaves C ⟶ spaces.{u}).app (op ⦋0⦌))
        ((functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).apply_symm_apply (edgeTarget u)))
    obtain ⟨_, h1', _⟩ := monoOfHomotopySieve_eval_simplicialNerveEdgeHom S d
    let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
    have htgt : spaces.{u}.δ 0 (SSet.yonedaEquiv (u ≫ ev)) = b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) :=
      (edge_δ_zero (u ≫ ev)).trans h1.symm
    rw [← htgt]
    exact h1'
  let χ (d : C _⦋0⦌) :
      π₀ (fullRepKan c (printedYonedaObject d)).obj ≃
        (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) :=
    (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject c)).symm.trans
      ((Iso.homCongr (eqToIso (rsComponentFunctor_obj_mk C d).symm)
        (eqToIso (rsComponentFunctor_obj_mk C c).symm)).trans ff.homEquiv.symm)
  have hχ_mem (d : C _⦋0⦌) (p : π₀ (fullRepKan c (printedYonedaObject d)).obj) :
      p ∈ sieveComponentSet S (printedYonedaObject d) ↔ S.arrows (χ d p) := by
    rw [← mem_sieveInRS_iff S d (χ d p)]
    have heq : eqToHom (rsComponentFunctor_obj_mk C d).symm ≫
        (rsComponentFunctor C).map (χ d p) ≫ eqToHom (rsComponentFunctor_obj_mk C c) =
        (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject c)).symm p := by
      have h1 : (rsComponentFunctor C).map (χ d p) =
          eqToHom (rsComponentFunctor_obj_mk C d) ≫
            (SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject c)).symm p ≫
            eqToHom (rsComponentFunctor_obj_mk C c).symm := by
        have := ff.homEquiv.apply_symm_apply
          ((Iso.homCongr (eqToIso (rsComponentFunctor_obj_mk C d).symm)
            (eqToIso (rsComponentFunctor_obj_mk C c).symm))
            ((SimplicialComponents.homEquiv (printedYonedaObject d) (printedYonedaObject c)).symm p))
        exact this
      rw [h1]; simp [Category.assoc]
    rw [heq]; rfl
  let eTgt (d : C _⦋0⦌) :
      π₀ (spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) :=
    (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (hb_val d))).trans (χ d)
  have (d : C _⦋0⦌) : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c).KanComplex :=
    rsKan C (printedYonedaObject d) (printedYonedaObject c)
  have hincl_range (d : C _⦋0⦌) (y : π₀ (fullRepKan c (printedYonedaObject d)).obj) :
      (∃ x : π₀ (sieveSubKan S (printedYonedaObject d)).obj,
        mapπ₀ (sieveSubIncl S (printedYonedaObject d)) x = y) ↔
      y ∈ sieveComponentSet S (printedYonedaObject d) := by
    have := range_mapπ₀_componentSubcomplex_ι (Y := printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c)
      (sieveComponentSet S (printedYonedaObject d))
      (ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d))) rfl rfl rfl y
    simpa [mapπ₀_id_apply] using this
  let eSub (d : C _⦋0⦌) :
      π₀ (sieveSubKan S (printedYonedaObject d)).obj ≃
        { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f } :=
    Equiv.ofBijective
      (fun x ↦ ⟨χ d (mapπ₀ (sieveSubIncl S (printedYonedaObject d)) x),
        (hχ_mem d _).1 ((hincl_range d _).1 ⟨x, rfl⟩)⟩)
      ⟨fun x₁ x₂ h ↦ injective_mapπ₀_componentSubcomplex_ι _ ((χ d).injective (congrArg Subtype.val h)),
       fun ⟨f, hf⟩ ↦ by
         obtain ⟨x, hx⟩ := (hincl_range d ((χ d).symm f)).2 ((hχ_mem d _).2 (by simpa using hf))
         exact ⟨x, Subtype.ext (by dsimp only; rw [hx, (χ d).apply_symm_apply])⟩⟩
  let eSrc (d : C _⦋0⦌) :
      π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f } :=
    (Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (ha_val d))).trans (eSub d)
  have hcast_hom : ∀ {K₁ K₂ : KanCat.{u}} (hK : K₁ = K₂) (q : π₀ K₁.obj),
      Equiv.cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hK) q = mapπ₀ (eqToHom hK).hom q := by
    rintro _ _ rfl _; simp
  have hsrc_eval (d : C _⦋0⦌) :
      (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
        (edgeVertex u 0) = a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) := by
    change (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
      (edgeSource u) = a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)
    rw [← (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).apply_symm_apply (edgeSource u)]
    exact heval_pt a (printedYonedaEvaluationVertex d)
  have htgt_eval (d : C _⦋0⦌) :
      (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
        (edgeVertex u 1) = b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) := by
    change (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
      (edgeTarget u) = b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)
    rw [← (functionSpaceVertexEquiv (UL.obj C.op) spaces.{u}).apply_symm_apply (edgeTarget u)]
    exact heval_pt b (printedYonedaEvaluationVertex d)
  have hu_compat : ∀ d x,
      eTgt d (spacesπ₀.map (homMk (((edgeOfMap u).map
          (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u} :
            presheaves C ⟶ spaces.{u})).ofEq (hsrc_eval d) (htgt_eval d))) x) = (eSrc d x).val := by
    intro d x
    let ev : presheaves C ⟶ spaces.{u} := evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
    let e_u := ((edgeOfMap u).map ev).ofEq (hsrc_eval d) (htgt_eval d)
    rw [spacesπ₀_map_homMk e_u x]
    dsimp only [eTgt, eSrc, eSub, Equiv.trans_apply, Equiv.ofBijective_apply]
    rw [hcast_hom (hb_val d), hcast_hom (ha_val d)]
    congr 1
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    obtain ⟨h0, h1, hhom⟩ := monoOfHomotopySieve_eval_simplicialNerveEdgeHom S d
    have he_edge : e_u.edge = SSet.yonedaEquiv (u ≫ ev) := (SSet.yonedaEquiv_comp u ev).symm
    have hsp : spacesHom e_u ≫ eqToHom (hb_val d) =
        eqToHom (ha_val d) ≫ ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) := by
      unfold spacesHom
      have hgen : ∀ (s₁ s₂ : spaces.{u} _⦋1⦌) (hs : s₁ = s₂),
          simplicialNerveEdgeHom s₁ =
            eqToHom (by rw [hs]) ≫ simplicialNerveEdgeHom s₂ ≫ eqToHom (by rw [hs]) := by
        rintro _ _ rfl; simp
      rw [hgen e_u.edge (SSet.yonedaEquiv (u ≫ ev)) he_edge]
      have hmid : simplicialNerveEdgeHom (SSet.yonedaEquiv (u ≫ ev)) =
          eqToHom h0 ≫ ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d)) ≫ eqToHom h1.symm := by
        dsimp only [u, ev]; rw [← hhom]; simp
      rw [hmid]; simp
    exact congrArg (fun k : spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d)) ⟶
        fullRepKan c (printedYonedaObject d) ↦ mapπ₀ k.hom x) hsp
  refine ⟨eSrc, eTgt, hu_compat, ?_⟩
  intro d₁ d₂ g e he
  let F : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory C :=
    (topUnit C).app (op ⦋1⦌) g.edge
  have hF0 : F.obj ⟨⟨0⟩⟩ = printedYonedaObject d₁ := by
    have hδ : (N.obj (realizationSingularCategory C)).δ 1 ((topUnit C).app (op ⦋1⦌) g.edge) =
        (topUnit C).app (op ⦋0⦌) d₁ :=
      ((SSet.δ_naturality_apply (topUnit C) 1 g.edge).symm).trans
        (congrArg ((topUnit C).app (op ⦋0⦌)) g.src_eq)
    exact (coherentNerveVertexEquiv_eval _).symm.trans
      ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
        (printedYonedaObject_unit d₁))
  have hF1 : F.obj ⟨⟨1⟩⟩ = printedYonedaObject d₂ := by
    have hδ : (N.obj (realizationSingularCategory C)).δ 0 ((topUnit C).app (op ⦋1⦌) g.edge) =
        (topUnit C).app (op ⦋0⦌) d₂ :=
      ((SSet.δ_naturality_apply (topUnit C) 0 g.edge).symm).trans
        (congrArg ((topUnit C).app (op ⦋0⦌)) g.tgt_eq)
    exact (coherentNerveVertexEquiv_eval _).symm.trans
      ((congrArg (coherentNerveVertexEquiv (realizationSingularCategory C)) hδ).trans
        (printedYonedaObject_unit d₂))
  let Fop : cosimplicialThickening.obj ⦋1⦌ ⟶ O (realizationSingularCategory C) :=
    (reversedNerveIso (realizationSingularCategory C)).hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm F)
  let fF := thickeningFunctorHom
    (C := ForgetEnrichment SSet.{u} (realizationSingularCategory C)) F thickenedIntervalPath
  -- Compute `(e.map b).edge` and `(e.map a).edge` via `sieveArrowUncurry_simplex`.
  have hb_edge : (e.map b).edge =
      (SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).comp SSet.{u}
        (sieveArrowEnrichedFunctor S) := by
    change b.app (op ⦋1⦌) e.edge = _
    rw [hb_eq]
    change (sieveArrowUncurry S).app (op ⦋1⦌)
        (e.edge, (SSet.const (stdSimplex.obj₀Equiv.symm 1)).app (op ⦋1⦌) e.edge) = _
    rw [sieveArrowUncurry_simplex]
    have h1 : (opFunctor.map (topUnit C) ≫ (reversedNerveIso _).hom).app (op ⦋1⦌) e.edge.down = Fop := by
      rw [he]; rfl
    have h2 : intervalToI₂Nerve.app (op ⦋1⦌)
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋1⦌)
          ((SSet.const (stdSimplex.obj₀Equiv.symm 1)).app (op ⦋1⦌) e.edge)).down) =
        constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)) := by
      refine EnrichedFunctor.ext SSet.{u} (fun i ↦ rfl) (fun i j ↦ ?_)
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton (ULift.up (1 : Fin 2) ⟶ ULift.up (1 : Fin 2)) := inferInstance
      exact @Subsingleton.elim _ hsub _ _
    rw [h1, h2]
  have ha_edge : (e.map a).edge =
      (SimplicialCategoryProduct.pair Fop
        (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)))).comp SSet.{u}
        (sieveArrowEnrichedFunctor S) := by
    change a.app (op ⦋1⦌) e.edge = _
    rw [ha_eq]
    change (sieveArrowUncurry S).app (op ⦋1⦌)
        (e.edge, (SSet.const (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋1⦌) e.edge) = _
    rw [sieveArrowUncurry_simplex]
    have h1 : (opFunctor.map (topUnit C) ≫ (reversedNerveIso _).hom).app (op ⦋1⦌) e.edge.down = Fop := by
      rw [he]; rfl
    have h2 : intervalToI₂Nerve.app (op ⦋1⦌)
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋1⦌)
          ((SSet.const (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋1⦌) e.edge)).down) =
        constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)) := by
      refine EnrichedFunctor.ext SSet.{u} (fun i ↦ rfl) (fun i j ↦ ?_)
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton (ULift.up (0 : Fin 2) ⟶ ULift.up (0 : Fin 2)) := inferInstance
      exact @Subsingleton.elim _ hsub _ _
    rw [h1, h2]
  let σb : spaces.{u} _⦋1⦌ :=
    (SimplicialCategoryProduct.pair Fop
      (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (1 : Fin 2)))).comp SSet.{u}
      (sieveArrowEnrichedFunctor S)
  let σa : spaces.{u} _⦋1⦌ :=
    (SimplicialCategoryProduct.pair Fop
      (constantLabel (cosimplicialThickening.obj ⦋1⦌) I₂ (ULift.up (0 : Fin 2)))).comp SSet.{u}
      (sieveArrowEnrichedFunctor S)
  obtain ⟨hσb_hom, hσ_comm⟩ := sieveEdge_simplicialNerveEdgeHom_props S F
  have hcomp_tr : ∀ (u₀ u₁ : realizationSingularCategory C)
      (hu₀ : u₀ = printedYonedaObject d₁) (hu₁ : u₁ = printedYonedaObject d₂)
      (m : (fullRepKan c u₁ : KanCat.{u}) ⟶ (fullRepKan c u₀ : KanCat.{u}))
      (f₀₁ : (u₀ ⟶[SSet.{u}] u₁) _⦋0⦌)
      (hm : ∀ x, m.hom.app (op ⦋0⦌) x = (eComp SSet.{u} u₀ u₁ (printedYonedaObject c)).app (op ⦋0⦌) (f₀₁, x))
      (z : (fullRepKan c (printedYonedaObject d₂)).obj _⦋0⦌),
      SimplicialComponents.homMk (((eqToHom (show fullRepKan c (printedYonedaObject d₂) = fullRepKan c u₁ by rw [hu₁])) ≫
        m ≫ (eqToHom (show fullRepKan c u₀ = fullRepKan c (printedYonedaObject d₁) by rw [hu₀]))).hom.app (op ⦋0⦌) z) =
        (eqToHom (congrArg SimplicialComponents.of hu₀.symm) ≫
          SimplicialComponents.homMk f₀₁ ≫
          eqToHom (congrArg SimplicialComponents.of hu₁)) ≫
        SimplicialComponents.homMk z := by
    rintro _ _ rfl rfl m f₀₁ hm z
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change SimplicialComponents.homMk (m.hom.app (op ⦋0⦌) z) = _
    rw [hm z]
    exact (SimplicialComponents.homMk_comp f₀₁ z).symm
  have hTgt_nat : ∀ y, eTgt d₁ (spacesπ₀.map (homMk (e.map b)) y) = homMk g ≫ eTgt d₂ y := by
    intro y
    rw [spacesπ₀_map_homMk (e.map b) y]
    dsimp only [eTgt, Equiv.trans_apply]
    rw [hcast_hom (hb_val d₁), hcast_hom (hb_val d₂)]
    have hmap_comp : mapπ₀ (eqToHom (hb_val d₁)).hom (mapπ₀ (spacesHom (e.map b)).hom y) =
        mapπ₀ ((eqToHom (hb_val d₂).symm ≫ spacesHom (e.map b) ≫ eqToHom (hb_val d₁)).hom)
          (mapπ₀ (eqToHom (hb_val d₂)).hom y) := by
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
      exact congrArg (fun k : spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d₂)) ⟶
          fullRepKan c (printedYonedaObject d₁) ↦ mapπ₀ k.hom y) (by simp)
    rw [hmap_comp]
    obtain ⟨z, hz⟩ := π₀.mk_surjective (mapπ₀ (eqToHom (hb_val d₂)).hom y)
    rw [← hz, mapπ₀_mk]
    have hsp : eqToHom (hb_val d₂).symm ≫ spacesHom (e.map b) ≫ eqToHom (hb_val d₁) =
        eqToHom (show fullRepKan c (printedYonedaObject d₂) = fullRepKan c (F.obj ⟨⟨1⟩⟩) by rw [hF1]) ≫
        simplicialNerveEdgeHom σb ≫
        eqToHom (show fullRepKan c (F.obj ⟨⟨0⟩⟩) = fullRepKan c (printedYonedaObject d₁) by rw [hF0]) := by
      unfold spacesHom
      have hgen : ∀ (s₁ s₂ : spaces.{u} _⦋1⦌) (hs : s₁ = s₂),
          simplicialNerveEdgeHom s₁ =
            eqToHom (by rw [hs]) ≫ simplicialNerveEdgeHom s₂ ≫ eqToHom (by rw [hs]) := by
        rintro _ _ rfl; simp
      rw [hgen (e.map b).edge σb hb_edge]
      simp [Category.assoc]
    rw [hsp]
    apply ff.map_injective
    rw [Functor.map_comp]
    have hχ_map (w : C _⦋0⦌) (q : π₀ (fullRepKan c (printedYonedaObject w)).obj) :
        (rsComponentFunctor C).map (χ w q) =
          eqToHom (rsComponentFunctor_obj_mk C w) ≫
            (SimplicialComponents.homEquiv (printedYonedaObject w) (printedYonedaObject c)).symm q ≫
            eqToHom (rsComponentFunctor_obj_mk C c).symm :=
      ff.homEquiv.apply_symm_apply _
    rw [hχ_map d₁, hχ_map d₂]
    change eqToHom (rsComponentFunctor_obj_mk C d₁) ≫
        SimplicialComponents.homMk _ ≫ eqToHom (rsComponentFunctor_obj_mk C c).symm = _
    rw [hcomp_tr (F.obj ⟨⟨0⟩⟩) (F.obj ⟨⟨1⟩⟩) hF0 hF1 (simplicialNerveEdgeHom σb)
      ((eHomEquiv SSet.{u} fF).app (op ⦋0⦌) PUnit.unit) hσb_hom z,
      topUnit_edge_eq_rsComponentFunctor g]
    simp [Category.assoc]
    rfl
  have hSrc_nat : ∀ x, (eSrc d₁ (spacesπ₀.map (homMk (e.map a)) x)).val = homMk g ≫ (eSrc d₂ x).val := by
    intro x
    rw [spacesπ₀_map_homMk (e.map a) x]
    dsimp only [eSrc, eSub, Equiv.trans_apply, Equiv.ofBijective_apply]
    rw [hcast_hom (ha_val d₁), hcast_hom (ha_val d₂)]
    have hcomm_sub : eqToHom (ha_val d₂).symm ≫ spacesHom (e.map a) ≫ eqToHom (ha_val d₁) ≫
        ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₁)) =
        ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₂)) ≫
        (eqToHom (hb_val d₂).symm ≫ spacesHom (e.map b) ≫ eqToHom (hb_val d₁)) := by
      have hspA : eqToHom (ha_val d₂).symm ≫ spacesHom (e.map a) ≫ eqToHom (ha_val d₁) =
          eqToHom (show sieveSubKan S (printedYonedaObject d₂) = sieveSubKan S (F.obj ⟨⟨1⟩⟩) by rw [hF1]) ≫
          simplicialNerveEdgeHom σa ≫
          eqToHom (show sieveSubKan S (F.obj ⟨⟨0⟩⟩) = sieveSubKan S (printedYonedaObject d₁) by rw [hF0]) := by
        unfold spacesHom
        have hgen : ∀ (s₁ s₂ : spaces.{u} _⦋1⦌) (hs : s₁ = s₂),
            simplicialNerveEdgeHom s₁ =
              eqToHom (by rw [hs]) ≫ simplicialNerveEdgeHom s₂ ≫ eqToHom (by rw [hs]) := by
          rintro _ _ rfl; simp
        rw [hgen (e.map a).edge σa ha_edge]
        simp [Category.assoc]
      have hspB : eqToHom (hb_val d₂).symm ≫ spacesHom (e.map b) ≫ eqToHom (hb_val d₁) =
          eqToHom (show fullRepKan c (printedYonedaObject d₂) = fullRepKan c (F.obj ⟨⟨1⟩⟩) by rw [hF1]) ≫
          simplicialNerveEdgeHom σb ≫
          eqToHom (show fullRepKan c (F.obj ⟨⟨0⟩⟩) = fullRepKan c (printedYonedaObject d₁) by rw [hF0]) := by
        unfold spacesHom
        have hgen : ∀ (s₁ s₂ : spaces.{u} _⦋1⦌) (hs : s₁ = s₂),
            simplicialNerveEdgeHom s₁ =
              eqToHom (by rw [hs]) ≫ simplicialNerveEdgeHom s₂ ≫ eqToHom (by rw [hs]) := by
          rintro _ _ rfl; simp
        rw [hgen (e.map b).edge σb hb_edge]
        simp [Category.assoc]
      have hA_assoc :
          eqToHom (ha_val d₂).symm ≫ spacesHom (e.map a) ≫ eqToHom (ha_val d₁) ≫
            ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₁)) =
          (eqToHom (ha_val d₂).symm ≫ spacesHom (e.map a) ≫ eqToHom (ha_val d₁)) ≫
            ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₁)) := by
        simp [Category.assoc]
      rw [hA_assoc, hspA, hspB]
      have hgen_sub : ∀ (u₀ u₁ : realizationSingularCategory C)
          (hu₀ : u₀ = printedYonedaObject d₁) (hu₁ : u₁ = printedYonedaObject d₂)
          (mA : sieveSubKan S u₁ ⟶ sieveSubKan S u₀) (mB : fullRepKan c u₁ ⟶ fullRepKan c u₀),
          mA ≫ ObjectProperty.homMk (sieveSubIncl S u₀) = ObjectProperty.homMk (sieveSubIncl S u₁) ≫ mB →
          (eqToHom (show sieveSubKan S (printedYonedaObject d₂) = sieveSubKan S u₁ by rw [hu₁]) ≫
            mA ≫ eqToHom (show sieveSubKan S u₀ = sieveSubKan S (printedYonedaObject d₁) by rw [hu₀])) ≫
            ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₁)) =
          ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₂)) ≫
            (eqToHom (show fullRepKan c (printedYonedaObject d₂) = fullRepKan c u₁ by rw [hu₁]) ≫
            mB ≫ eqToHom (show fullRepKan c u₀ = fullRepKan c (printedYonedaObject d₁) by rw [hu₀])) := by
        rintro _ _ rfl rfl mA mB hm; simpa using hm
      exact hgen_sub (F.obj ⟨⟨0⟩⟩) (F.obj ⟨⟨1⟩⟩) hF0 hF1 _ _ hσ_comm
    have hstep := congrArg (fun k : sieveSubKan S (printedYonedaObject d₂) ⟶
        fullRepKan c (printedYonedaObject d₁) ↦ mapπ₀ k.hom (mapπ₀ (eqToHom (ha_val d₂)).hom x)) hcomm_sub
    have hL : mapπ₀ (sieveSubIncl S (printedYonedaObject d₁))
          (mapπ₀ (eqToHom (ha_val d₁)).hom (mapπ₀ (spacesHom (e.map a)).hom x)) =
        mapπ₀ (eqToHom (ha_val d₂).symm ≫ spacesHom (e.map a) ≫ eqToHom (ha_val d₁) ≫
          ObjectProperty.homMk (sieveSubIncl S (printedYonedaObject d₁))).hom
          (mapπ₀ (eqToHom (ha_val d₂)).hom x) := by
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
      exact congrArg (fun k : spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d₂)) ⟶
          fullRepKan c (printedYonedaObject d₁) ↦ mapπ₀ k.hom x) (by simp)
    rw [hL, hstep]
    have hR := hTgt_nat (mapπ₀ (eqToHom (hb_val d₂).symm).hom
      (mapπ₀ (sieveSubIncl S (printedYonedaObject d₂)) (mapπ₀ (eqToHom (ha_val d₂)).hom x)))
    rw [spacesπ₀_map_homMk (e.map b)] at hR
    dsimp only [eTgt, Equiv.trans_apply] at hR
    rw [hcast_hom (hb_val d₁), hcast_hom (hb_val d₂)] at hR
    have hR1 : mapπ₀ (eqToHom (hb_val d₂)).hom (mapπ₀ (eqToHom (hb_val d₂).symm).hom
        (mapπ₀ (sieveSubIncl S (printedYonedaObject d₂)) (mapπ₀ (eqToHom (ha_val d₂)).hom x))) =
        mapπ₀ (sieveSubIncl S (printedYonedaObject d₂)) (mapπ₀ (eqToHom (ha_val d₂)).hom x) := by
      rw [← mapπ₀_comp_apply]
      have hid : eqToHom (hb_val d₂).symm ≫ eqToHom (hb_val d₂) = 𝟙 _ := by simp
      exact (congrArg (fun k : fullRepKan c (printedYonedaObject d₂) ⟶
          fullRepKan c (printedYonedaObject d₂) ↦ mapπ₀ k.hom _) hid).trans (mapπ₀_id_apply _)
    rw [hR1] at hR
    rw [← hR]
    congr 1
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun k : spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d₂)) ⟶
        fullRepKan c (printedYonedaObject d₁) ↦ mapπ₀ k.hom x) (by simp)
  exact ⟨hSrc_nat, hTgt_nat⟩

end

end HigherToposTheory
