module

public import HigherToposTheory.Chapter6.MappingSpaceLoops
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter6.RightFibrationFibreLoops
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.MappingSpaceLoops

/-!
# Loops in a space of morphisms and morphisms to an object over a final object

The space of morphisms from the source of `d` to `x` is the fibre of the right fibration from the
arrows to `x` to `C`. So the action `sliceObjectLoop` of its fundamental group on `d` is described
by the results on fibres of right fibrations.

- `bijective_sliceObjectLoop_comp`: the action on the morphisms from `d` to an object over a final
  object is simply transitive.
- `exists_sliceObjectLoop_comp_eq`: two morphisms from `d` with the same image in `C` differ by the
  action.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C S S' T : SSet.{u}} {x : C _⦋0⦌}

section Fat

private theorem inr_fatHomEquiv (a : T ⟶ C) (g : S ⟶ fatUndercategoryFiber a (SSet.const x)) :
    fatJoinInr _ _ ≫ (fatUndercategoryHomEquiv a S (g ≫ pullback.fst _ _)).val = SSet.const x := by
  rw [← fatUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
    ← Category.assoc, SSet.comp_const]

private def fatArrows (a : T ⟶ C) (g : S ⟶ fatUndercategoryFiber a (SSet.const x)) :
    T ⊗ S ⟶ arrowsTo x :=
  arrowsMk (fatJoinCylinder _ _ ≫ (fatUndercategoryHomEquiv a S (g ≫ pullback.fst _ _)).val) (by
    rw [ι₁_fatJoinCylinder_assoc, inr_fatHomEquiv, SSet.comp_const])

private theorem fatArrows_source (a : T ⟶ C) (g : S ⟶ fatUndercategoryFiber a (SSet.const x)) :
    fatArrows a g ≫ pullback.fst _ _ ≫ arrowEndpoint C 0 = fst _ _ ≫ a := by
  rw [fatArrows, arrowsMk_source, ι₀_fatJoinCylinder_assoc,
    (fatUndercategoryHomEquiv a S (g ≫ pullback.fst _ _)).2]

private theorem whiskerLeft_fatArrows (a : T ⟶ C) (k : S' ⟶ S)
    (g : S ⟶ fatUndercategoryFiber a (SSet.const x)) :
    T ◁ k ≫ fatArrows a g = fatArrows a (k ≫ g) := by
  rw [fatArrows, fatArrows, comp_arrowsMk]
  apply arrowsMk_congr
  have h := fatUndercategoryHomEquiv_naturality a k (g ≫ pullback.fst _ _)
  rw [← Category.assoc] at h
  rw [h, ← id_tensorHom, ← fatJoin.cylinder_map_assoc]

private theorem coconesToArrows_eq (a : T ⟶ C) :
    coconesToArrows (x := x) a = fatArrows a (fatUndercategoryFiberComparison a _) := by
  apply arrowsMk_congr
  rw [fatUndercategoryFiberComparison_fst, fatUndercategoryHomEquiv_comparison]
  rfl

private theorem arrowsMk_injective {h h' : S ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    {hh : SSet.ι₁ ≫ h = SSet.const x} {hh' : SSet.ι₁ ≫ h' = SSet.const x}
    (e : arrowsMk h hh = arrowsMk h' hh') : h = h' := by
  have := congrArg (· ≫ pullback.fst _ _) e
  rw [arrowsMk_fst, arrowsMk_fst] at this
  exact (cancel_epi _).1 (MonoidalClosed.curry_injective this)

private theorem fatArrows_injective (a : T ⟶ C)
    {g g' : S ⟶ fatUndercategoryFiber a (SSet.const x)} (h : fatArrows a g = fatArrows a g') :
    g = g' := by
  refine pullback.hom_ext ((fatUndercategoryHomEquiv a S).injective (Subtype.ext
    (fatJoin.hom_ext ?_ (arrowsMk_injective h) ?_))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact (fatUndercategoryHomEquiv a S _).2.trans (fatUndercategoryHomEquiv a S _).2.symm
  · rw [inr_fatHomEquiv, inr_fatHomEquiv]

private theorem exists_arrowsMk_eq (f : S ⟶ arrowsTo x) :
    ∃ (h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C) (hh : SSet.ι₁ ≫ h = SSet.const x), f = arrowsMk h hh := by
  let h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
    (β_ S (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry (f ≫ pullback.fst _ _)
  have hf : MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) S).hom ≫ h) = f ≫ pullback.fst _ _ := by
    dsimp only [h]
    rw [SymmetricCategory.symmetry_assoc, MonoidalClosed.curry_uncurry]
  have hh : SSet.ι₁ ≫ h = SSet.const x := by
    have := congrArg (· ≫ arrowEndpoint C 1) hf
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const] at this
    refine Eq.trans ?_ this
    refine Eq.trans ?_ (LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 _).symm
    rw [← LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    simp [h]
  exact ⟨h, hh, arrowsTo_hom_ext (hf.symm.trans (arrowsMk_fst h hh).symm)⟩

private theorem fatArrows_surjective (a : T ⟶ C) (f : T ⊗ S ⟶ arrowsTo x)
    (hf : f ≫ pullback.fst _ _ ≫ arrowEndpoint C 0 = fst _ _ ≫ a) :
    ∃ g : S ⟶ fatUndercategoryFiber a (SSet.const x), fatArrows a g = f := by
  obtain ⟨h, hh, rfl⟩ := exists_arrowsMk_eq f
  rw [arrowsMk_source] at hf
  let m : fatJoin T S ⟶ C := fatJoin.desc a h (SSet.const x) hf (by rw [hh, SSet.comp_const])
  let g₀ : S ⟶ fatUndercategory a := (fatUndercategoryHomEquiv a S).symm ⟨m, by simp [m]⟩
  have hg₀ : (fatUndercategoryHomEquiv a S g₀).val = m :=
    congrArg Subtype.val ((fatUndercategoryHomEquiv a S).apply_symm_apply _)
  refine ⟨pullback.lift g₀ (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
  · rw [fatUndercategoryProjection_homEquiv, hg₀, SSet.comp_const]
    simp [m]
  · apply arrowsMk_congr
    rw [pullback.lift_fst, hg₀]
    simp [m]

end Fat

section Fibre

variable (x) in
/-- The source of an arrow to `x`. -/
private abbrev arrowsSource : arrowsTo x ⟶ C := pullback.fst _ _ ≫ arrowEndpoint C 0

private theorem isRightFibration_arrowsSource [C.Quasicategory] :
    IsRightFibration (arrowsSource x) := by
  have h := isRightFibration_fatOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  rw [← fatOvercategoryFixedTargetIso_hom_source] at h
  rw [isRightFibration_iff_rightFibrations] at h ⊢
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 h

variable (S) in
private def pointIso : (Δ[0] : SSet.{u}) ⊗ S ≅ S where
  hom := snd _ _
  inv := lift (SSet.const pt) (𝟙 S)
  hom_inv_id := by
    ext1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by simp

variable {t : C _⦋0⦌}

private def fibreArrows (g : S ⟶ fatUndercategoryFiber (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    (SSet.const x)) : S ⟶ pullback (arrowsSource x) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift ((pointIso S).inv ≫ fatArrows _ g) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, fatArrows_source, SSet.comp_const, SSet.comp_const, SSet.comp_const])

private theorem comp_fibreArrows (k : S' ⟶ S)
    (g : S ⟶ fatUndercategoryFiber (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const x)) :
    k ≫ fibreArrows g = fibreArrows (k ≫ g) := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, fibreArrows, fibreArrows, pullback.lift_fst, pullback.lift_fst,
    ← whiskerLeft_fatArrows, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext1 <;> simp [pointIso, SSet.comp_const]

private theorem bijective_fibreArrows : Function.Bijective
    (fibreArrows (x := x) (t := t) (S := S)) := by
  constructor
  · intro g g' h
    have := congrArg (· ≫ pullback.fst _ _) h
    simp only [fibreArrows, pullback.lift_fst] at this
    exact fatArrows_injective _ ((cancel_epi _).1 this)
  · intro f
    obtain ⟨g, hg⟩ := fatArrows_surjective (x := x) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
      ((pointIso S).hom ≫ f ≫ pullback.fst _ _) (by
        have := congrArg ((pointIso S).hom ≫ f ≫ ·) (pullback.condition (f := arrowsSource x)
          (g := (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)))
        simp only [SSet.comp_const] at this ⊢
        simpa only [Category.assoc] using this)
    refine ⟨g, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    rw [fibreArrows, pullback.lift_fst, hg, Iso.inv_hom_id_assoc]

private instance : IsIso (fibreArrows (x := x) (t := t) (𝟙 _)) := by
  apply isIso_of_yoneda_map_bijective
  intro S
  convert bijective_fibreArrows (x := x) (t := t) (S := S) using 2 with g
  rw [comp_fibreArrows, Category.comp_id]

/-- The space of morphisms as the fibre of the space of arrows. -/
private def mapsToFibre : coconesTo x (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ⟶
    pullback (arrowsSource x) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
  fibreArrows (fatUndercategoryFiberComparison _ _)

private theorem mapsToFibre_fst : mapsToFibre (x := x) (t := t) ≫ pullback.fst _ _ =
    lift (SSet.const pt) (𝟙 _) ≫ coconesToArrows _ := by
  rw [mapsToFibre, fibreArrows, pullback.lift_fst, coconesToArrows_eq]
  rfl

private instance isEquivalence_mapsToFibre [C.Quasicategory] :
    (mapHomotopyCategory (mapsToFibre (x := x) (t := t))).IsEquivalence := by
  have := kanComplex_fatUndercategoryFiber (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const x)
  have h := (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const x))
  have h' : mapsToFibre (x := x) (t := t) =
      fatUndercategoryFiberComparison _ _ ≫ fibreArrows (𝟙 _) := by
    rw [comp_fibreArrows, Category.comp_id, mapsToFibre]
  have h'' : categoricalEquivalences (mapsToFibre (x := x) (t := t)) := by
    rw [h']
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h
  exact (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    h'').isEquivalence_mapHomotopyCategory

variable [C.Quasicategory]

private theorem bijective_mapsToFibre_loop
    (p : (coconesTo x (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    {v : (arrowsTo x) _⦋0⦌} (hv : IsFinal C ((arrowsSource x).app (op ⦋0⦌) v))
    (o : HomotopyCategory.mk ((mapsToFibre ≫ pullback.fst _ _).app (op ⦋0⦌) p) ⟶ .mk v) :
    Function.Bijective fun a : SimplicialHomotopyGroup _ 1 p ↦
      (mapHomotopyCategory (mapsToFibre ≫ pullback.fst (arrowsSource x) _)).map
        (SimplicialHomotopyGroup.loopHom a) ≫ o := by
  obtain ⟨o, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom o
  have h₁ := bijective_comp_of_isFinal isRightFibration_arrowsSource hv
    (mapsToFibre.app (op ⦋0⦌) p) o
  have h₂ : Function.Bijective fun φ : HomotopyCategory.mk p ⟶ .mk p ↦
      (mapHomotopyCategory (mapsToFibre (x := x) (t := t))).map φ :=
    ⟨fun _ _ h ↦ Functor.map_injective _ h, Functor.map_surjective _⟩
  have h : (fun a : SimplicialHomotopyGroup _ 1 p ↦
      (mapHomotopyCategory (mapsToFibre ≫ pullback.fst (arrowsSource x) (SSet.const t))).map
        (SimplicialHomotopyGroup.loopHom a) ≫ homMk o) =
      fun a ↦ (mapHomotopyCategory (pullback.fst (arrowsSource x) (SSet.const t))).map
        ((mapHomotopyCategory mapsToFibre).map (SimplicialHomotopyGroup.loopHom a)) ≫ homMk o := ?_
  · refine h ▸ ?_
    exact (h₁.comp h₂).comp SimplicialHomotopyGroup.bijective_loopHom
  funext a
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (SimplicialHomotopyGroup.loopHom a)
  rw [← he]
  rfl

private theorem exists_mapsToFibre_loop
    (p : (coconesTo x (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) {y : (arrowsTo x) _⦋0⦌}
    (g g' : HomotopyCategory.mk ((mapsToFibre ≫ pullback.fst _ _).app (op ⦋0⦌) p) ⟶ .mk y)
    (H : (mapHomotopyCategory (arrowsSource x)).map g =
      (mapHomotopyCategory (arrowsSource x)).map g') :
    ∃ a : SimplicialHomotopyGroup _ 1 p,
      (mapHomotopyCategory (mapsToFibre ≫ pullback.fst (arrowsSource x) _)).map
        (SimplicialHomotopyGroup.loopHom a) ≫ g = g' := by
  obtain ⟨g, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  obtain ⟨g', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g'
  have : InnerFibration (arrowsSource x) :=
    ⟨LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _
      ((isRightFibration_iff_rightFibrations _).1 isRightFibration_arrowsSource)⟩
  obtain ⟨φ, hφ⟩ := exists_fibre_comp_eq isRightFibration_arrowsSource
    (mapsToFibre.app (op ⦋0⦌) p) g g' H
  have hsurj := (mapHomotopyCategory (mapsToFibre (x := x) (t := t))).map_surjective
    (X := HomotopyCategory.mk p) (Y := HomotopyCategory.mk p)
  obtain ⟨ψ, rfl⟩ := hsurj φ
  obtain ⟨a, rfl⟩ := SimplicialHomotopyGroup.bijective_loopHom.2 ψ
  refine ⟨a, Eq.trans ?_ hφ⟩
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (SimplicialHomotopyGroup.loopHom a)
  rw [← he]
  rfl

omit [C.Quasicategory] in
private theorem const_app_edge {X : SSet.{u}} (e : X _⦋1⦌) :
    (SSet.const pt : X ⟶ (Δ[0] : SSet.{u})).app (op ⦋1⦌) e = (Edge.id (pt.{u})).edge :=
  SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem exists_pairEdge {a : (Δ[0] : SSet.{u}) ⟶ C} (ha : a = SSet.const t)
    (p : (coconesTo x a) _⦋0⦌) {y : (arrowsTo x) _⦋0⦌}
    (hy : (coconesToArrows a).app (op ⦋0⦌) (pt, p) = y) :
    ∃ F : SimplicialHomotopyGroup _ 1 p → (HomotopyCategory.mk y ⟶ HomotopyCategory.mk y),
      (∀ q, F (.mk q) = homMk ((pairEdge (coconesToArrows a) (.id pt)
        (SimplicialHomotopyGroup.loopEdge q)).ofEq hy hy)) ∧
      (∀ {v : (arrowsTo x) _⦋0⦌} (_ : IsFinal C ((arrowsSource x).app (op ⦋0⦌) v))
        (o : HomotopyCategory.mk y ⟶ HomotopyCategory.mk v),
          Function.Bijective fun s ↦ F s ≫ o) ∧
      ∀ {v : (arrowsTo x) _⦋0⦌} (g g' : HomotopyCategory.mk y ⟶ HomotopyCategory.mk v),
        (mapHomotopyCategory (arrowsSource x)).map g =
          (mapHomotopyCategory (arrowsSource x)).map g' → ∃ s, F s ≫ g = g' := by
  subst ha
  have hm (n : ℕ) (e : (coconesTo x (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋n⦌) :
      (mapsToFibre ≫ pullback.fst _ _).app (op ⦋n⦌) e =
        (coconesToArrows _).app (op ⦋n⦌)
          ((SSet.const pt : _ ⟶ (Δ[0] : SSet.{u})).app (op ⦋n⦌) e, e) :=
    ConcreteCategory.congr_hom (congr_app mapsToFibre_fst (op ⦋n⦌)) e
  have hy' : (mapsToFibre ≫ pullback.fst _ _).app (op ⦋0⦌) p = y := by
    refine (hm 0 p).trans (Eq.trans ?_ hy)
    exact congrArg (fun z ↦ (coconesToArrows _).app (op ⦋0⦌) (z, p)) (pt_eq _)
  subst hy'
  refine ⟨_, fun q ↦ ?_, fun hv o ↦ bijective_mapsToFibre_loop p hv o,
    fun g g' ↦ exists_mapsToFibre_loop p g g'⟩
  rw [SimplicialHomotopyGroup.loopHom_mk]
  refine congrArg homMk (Edge.ext ?_)
  refine (hm 1 _).trans ?_
  refine congrArg (fun z ↦ (coconesToArrows _).app (op ⦋1⦌) (z, _)) ?_
  exact const_app_edge _

/-- **Loops and morphisms to an object over a final object.** Let `v` be an object of the slice over
`x` whose source is final in `C`, and let `o : d ⟶ v` be a morphism of the homotopy category of the
slice. Every morphism `d ⟶ v` is the composition of the action of a unique element of the
fundamental group of the space of morphisms with `o`. -/
theorem bijective_sliceObjectLoop_comp
    {d v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hv : IsFinal C ((simplicialOvercategoryProjection _).app (op ⦋0⦌) v))
    (o : HomotopyCategory.mk d ⟶ HomotopyCategory.mk v) :
    Function.Bijective fun a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d) ↦
      sliceObjectLoop d a ≫ o := by
  let J := mapHomotopyCategory (sliceToArrows x)
  have hv' : IsFinal C ((arrowsSource x).app (op ⦋0⦌) ((sliceToArrows x).app (op ⦋0⦌) v)) := by
    have := ConcreteCategory.congr_hom (congr_app (overcategoryToFixedTargetArrowFiber_source
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (op ⦋0⦌)) v
    exact this ▸ hv
  obtain ⟨F, hF, hF', -⟩ := exists_pairEdge (x := x)
    (a := SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _)
    (by rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]) (sliceObjectPoint d)
    (coconesToArrows_pt d)
  replace hF' := hF' hv' (J.map o)
  have h : (fun a ↦ J.map (sliceObjectLoop d a ≫ o)) = fun a ↦ F a ≫ J.map o := by
    funext a
    obtain ⟨p, rfl⟩ := a.mk_surjective
    rw [Functor.map_comp, hF]
    exact congrArg (· ≫ J.map o) (map_sliceObjectLoop d p)
  replace hF' : Function.Bijective (fun a ↦ J.map (sliceObjectLoop d a ≫ o)) := h ▸ hF'
  exact ⟨fun a b hab ↦ hF'.1 (congrArg J.map hab), fun g ↦ by
    obtain ⟨a, ha⟩ := hF'.2 (J.map g)
    exact ⟨a, J.map_injective ha⟩⟩

private theorem map_eq_map_of_comp {Z E D : SSet.{u}} [Z.Quasicategory] {J : Z ⟶ E} {q : E ⟶ D}
    {r : Z ⟶ D} (h : J ≫ q = r) {z y : Z _⦋0⦌} (f f' : HomotopyCategory.mk z ⟶ .mk y)
    (hf : (mapHomotopyCategory r).map f = (mapHomotopyCategory r).map f') :
    (mapHomotopyCategory q).map ((mapHomotopyCategory J).map f) =
      (mapHomotopyCategory q).map ((mapHomotopyCategory J).map f') := by
  subst h
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f'
  exact hf

/-- **Loops and morphisms with the same image.** Two morphisms `d ⟶ y` of the homotopy category of
the slice over `x` with the same image in the homotopy category of `C` differ by the action of an
element of the fundamental group of the space of morphisms. -/
theorem exists_sliceObjectLoop_comp_eq
    {d y : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (h h' : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y)
    (H : (mapHomotopyCategory (simplicialOvercategoryProjection _)).map h =
      (mapHomotopyCategory (simplicialOvercategoryProjection _)).map h') :
    ∃ a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d),
      h' = sliceObjectLoop d a ≫ h := by
  let J := mapHomotopyCategory (sliceToArrows x)
  obtain ⟨F, hF, -, hF'⟩ := exists_pairEdge (x := x)
    (a := SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _)
    (by rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]) (sliceObjectPoint d)
    (coconesToArrows_pt d)
  obtain ⟨a, ha⟩ := hF' (J.map h) (J.map h')
    (map_eq_map_of_comp (overcategoryToFixedTargetArrowFiber_source _) h h' H)
  refine ⟨a, J.map_injective ?_⟩
  obtain ⟨p, rfl⟩ := a.mk_surjective
  rw [Functor.map_comp, ← ha, hF]
  exact congrArg (· ≫ J.map h) (map_sliceObjectLoop d p).symm

end Fibre

end

end HigherToposTheory
