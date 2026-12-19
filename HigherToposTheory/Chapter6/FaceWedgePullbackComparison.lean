module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter4.CategoryOfSimplices
import HigherToposTheory.Chapter2.CartesianFibrationEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.IteratedOvercategory
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Comparison of wedge restrictions with the coherent square

The cospan selects the two faces and their shared vertex in the category of
simplices of the wedge. For a simplex of the wedge the least face containing
its image yields an initial object of the relevant comma category. This
also works when the selected simplex of one face coincides with that of
the common vertex.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (leftJoinExtensions leftJoinExtensionsRestrict leftJoinExtensionsRestrict_comp
   isIso_leftJoinExtensionsRestrict rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
   leftAnodyneExtensions_of_section leftAnodyneExtensions_iff_op_rightAnodyneExtensions
   rlp_monomorphisms_op_iff rightAnodyneExtensions leftAnodyneExtensions rightFibrations
   simplicialJoin simplicialJoinInr simplicialJoinUnderRight simplicialJoinUnderRightAdjunction
   simplicialJoinUnderRight_homEquiv_app_right overcategoryConeDiagram
   overcategoryConeDiagram_eq_right simplicialJoinInr_overcategoryConeDiagram
   isFinal_iff_rlp_leftJoinExtensionsProjection iteratedOvercategoryIso
   iteratedOvercategoryIso_hom_comp_restrict simplicialJoinBifunctor)

universe u

namespace HigherToposTheory.SimplicialObjectRestriction

noncomputable section

private theorem categoricalEquivalences_leftJoinExtensionsRestrict_of_op_cofinal
    {K L C : SSet.{u}} [C.Quasicategory] (k : K ⟶ L) (p : L.op ⟶ C)
    (hk : IsCofinal k) :
    categoricalEquivalences (leftJoinExtensionsRestrict (opFunctor.map k) p) := by
  obtain ⟨A, a, q, ha, hq, rfl⟩ := (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations k).1 hk
  have ha' : leftAnodyneExtensions (opFunctor.map a) := by
    let e : Arrow.mk (opFunctor.map (opFunctor.map a)) ≅ Arrow.mk a :=
      Arrow.isoMk (opFunctorCompOpFunctorIso.app _) (opFunctorCompOpFunctorIso.app _)
        (opFunctorCompOpFunctorIso.hom.naturality a).symm
    exact (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).2
      ((rightFibrations.llp.arrow_mk_iso_iff e).2
        ((isRightAnodyne_iff_rightAnodyneExtensions a).1 ha))
  let q' := opFunctor.map q
  have hq' : (monomorphisms SSet.{u}).rlp q' := (rlp_monomorphisms_op_iff q).2 (by
    rw [SSet.rlp_monomorphisms]
    exact hq)
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hq'
  have hsec := rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne s
    (leftAnodyneExtensions_of_section hq' s hs) (q' ≫ p)
  have hcomp : categoricalEquivalences (leftJoinExtensionsRestrict (s ≫ q') p) := by
    have hIso : IsIso (s ≫ q') := by rw [hs]; infer_instance
    let : IsIso (leftJoinExtensionsRestrict (s ≫ q') p) :=
      isIso_leftJoinExtensionsRestrict _ _
    exact categoricalEquivalences.of_isIso _
  rw [leftJoinExtensionsRestrict_comp, ← Category.assoc,
    categoricalEquivalences.cancel_right_of_respectsIso] at hcomp
  have hQ := categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalence_of_rlp_monomorphisms hsec) hcomp
  rw [opFunctor.map_comp, leftJoinExtensionsRestrict_comp, ← Category.assoc,
    categoricalEquivalences.cancel_right_of_respectsIso]
  exact categoricalEquivalences.comp_mem _ _ hQ
    (categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne _ ha' (q' ≫ p)))

/-- A cofinal ordinary indexing map induces a categorical equivalence on
the overcategories of the actual diagrams on the opposite nerves. -/
theorem categoricalEquivalences_overcategoryRestrict_of_op_cofinal
    {K L C : SSet.{u}} [C.Quasicategory] (k : K ⟶ L) (p : L.op ⟶ C)
    (hk : IsCofinal k) :
    categoricalEquivalences (simplicialOvercategoryRestrict (opFunctor.map k) (p := p) rfl) :=
  (categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared p)
      (simplicialOvercategoryIsoShared (opFunctor.map k ≫ p))
      (simplicialOvercategoryRestrict_isoShared (opFunctor.map k) p).symm)).2
    (categoricalEquivalences_leftJoinExtensionsRestrict_of_op_cofinal k p hk)

theorem overcategoryRestrict_comp
    {A B D C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D) {a : A ⟶ C} {b : B ⟶ C} {d : D ⟶ C}
    (hi : i ≫ b = a) (hj : j ≫ d = b) :
    simplicialOvercategoryRestrict (i ≫ j) (show (i ≫ j) ≫ d = a by rw [Category.assoc, hj, hi]) =
      simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi := by
  have hb : (i ≫ j) ≫ d = a := by rw [Category.assoc, hj, hi]
  change simplicialOvercategoryRestrict (i ≫ j) hb = _
  let X := simplicialOvercategory d
  apply (simplicialOvercategoryHomEquiv a X).injective
  apply Subtype.ext
  have h {E F : SSet.{u}} (k : E ⟶ F) {p : F ⟶ C} {q : E ⟶ C} (hk : k ≫ p = q)
      (x : X ⟶ simplicialOvercategory p) :
      (simplicialOvercategoryHomEquiv q X (x ≫ simplicialOvercategoryRestrict k hk)).val =
        simplicialJoinBifunctor.map (𝟙 X ×ₘ k) ≫ (simplicialOvercategoryHomEquiv p X x).val :=
    simplicialOvercategoryHomEquiv_restrict k hk x
  rw [← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) hb), h,
    ← Category.id_comp (simplicialOvercategoryRestrict j hj), h, h,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

theorem categoricalEquivalences_overcategoryRestrict_congr
    {A B C : SSet.{u}} (k : A ⟶ B) (p : B ⟶ C) {q : A ⟶ C} (h : k ≫ p = q) :
    categoricalEquivalences (simplicialOvercategoryRestrict k h) ↔
      categoricalEquivalences (simplicialOvercategoryRestrict k (p := p) rfl) := by
  subst q
  rfl

/-- Precomposing the opposite of a cofinal shape map by a shape
isomorphism still induces an equivalence on the actual overcategories. -/
theorem categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
    {A K L C : SSet.{u}} [C.Quasicategory] (e : A ≅ K.op) (k : K ⟶ L) (p : L.op ⟶ C)
    (hk : IsCofinal k) :
    categoricalEquivalences (simplicialOvercategoryRestrict (e.hom ≫ opFunctor.map k)
      (p := p) rfl) := by
  let q := opFunctor.map k ≫ p
  rw [overcategoryRestrict_comp e.hom (opFunctor.map k)
    (a := (e.hom ≫ opFunctor.map k) ≫ p) (Category.assoc _ _ _).symm rfl]
  have hIso : IsIso (leftJoinExtensionsRestrict e.hom q) :=
    isIso_leftJoinExtensionsRestrict _ _
  have hE := (categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared q)
      (simplicialOvercategoryIsoShared (e.hom ≫ q)) (simplicialOvercategoryRestrict_isoShared e.hom q).symm)).2
    (categoricalEquivalences.of_isIso (leftJoinExtensionsRestrict e.hom q))
  have hE' : categoricalEquivalences (simplicialOvercategoryRestrict e.hom
      (p := q) (r := (e.hom ≫ opFunctor.map k) ≫ p) (Category.assoc _ _ _).symm) := by
    exact (categoricalEquivalences_overcategoryRestrict_congr e.hom q
      (Category.assoc _ _ _).symm).2 hE
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryRestrict_of_op_cofinal k p hk) hE'

/-- A commuting square of diagram shapes with equivalent vertical cone
restrictions compares the two horizontal cone restrictions. -/
theorem categoricalEquivalences_overcategoryRestrict_iff_of_square
    {A B K L C : SSet.{u}} (i : A ⟶ B) (g : K ⟶ L) (a : B ⟶ L) (b : A ⟶ K)
    (hIndex : i ≫ a = b ≫ g) (p : L ⟶ C) (q : K ⟶ C) (hDiag : g ≫ p = q)
    (hl : categoricalEquivalences (simplicialOvercategoryRestrict a (p := p) rfl))
    (hr : categoricalEquivalences (simplicialOvercategoryRestrict b (p := q) rfl)) :
    categoricalEquivalences (simplicialOvercategoryRestrict g hDiag) ↔
      categoricalEquivalences (simplicialOvercategoryRestrict i (p := a ≫ p) rfl) := by
  let r := i ≫ a ≫ p
  have hCone : b ≫ q = r := by
    change b ≫ q = i ≫ a ≫ p
    rw [← hDiag, ← Category.assoc, ← hIndex, Category.assoc]
  let top := simplicialOvercategoryRestrict g (p := p) (r := q) hDiag
  let left := simplicialOvercategoryRestrict a (p := p) (r := a ≫ p) rfl
  let bottom := simplicialOvercategoryRestrict i (p := a ≫ p) (r := r) rfl
  let right := simplicialOvercategoryRestrict b (p := q) (r := r) hCone
  have hright : categoricalEquivalences right :=
    (categoricalEquivalences_overcategoryRestrict_congr b q hCone).2 hr
  have hcomp : top ≫ right = left ≫ bottom := by
    have h₁ : (b ≫ g) ≫ p = r := by rw [Category.assoc, hDiag, hCone]
    have h₂ : (i ≫ a) ≫ p = r := Category.assoc _ _ _
    have hshape {k k' : A ⟶ L} (hk : k = k') (hk₁ : k ≫ p = r) (hk₂ : k' ≫ p = r) :
        simplicialOvercategoryRestrict k hk₁ = simplicialOvercategoryRestrict k' hk₂ := by
      subst k'
      rfl
    exact (overcategoryRestrict_comp b g hCone hDiag).symm.trans
      ((hshape hIndex.symm h₁ h₂).trans (overcategoryRestrict_comp i a rfl rfl))
  change categoricalEquivalences top ↔ categoricalEquivalences bottom
  constructor
  · intro ht
    apply categoricalEquivalences.of_precomp left bottom hl
    rw [← hcomp]
    exact categoricalEquivalences.comp_mem _ _ ht hright
  · intro hb
    apply categoricalEquivalences.of_postcomp top right hright
    rw [hcomp]
    exact categoricalEquivalences.comp_mem _ _ hl hb

/-- Restricting cones from a given cone to its base is a categorical
equivalence exactly when the given cone is limiting. -/
theorem categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram
    {K C : SSet.{u}} [C.Quasicategory] (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    categoricalEquivalences (simplicialOvercategoryRestrict (simplicialJoinInr Δ[0] K)
      (p := f) rfl) ↔ IsLimitDiagram f := by
  let ι := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let p := ι ≫ f
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let c' := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  have hcat := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    (simplicialOvercategoryRestrict ι (p := f) rfl)).symm
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : Mono ι := LeanFormalizations.Quasicategories.mono_inr _ _
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (isRightFibration_simplicialOvercategoryRestrict ι (p := f) rfl)).1
  refine hcat.trans ((isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration
    _ hCart).trans ?_)
  change modelCategoryQuillen.I.rlp (simplicialOvercategoryRestrict ι (p := f) rfl) ↔ _
  rw [← SSet.rlp_monomorphisms]
  change (monomorphisms SSet.{u}).rlp (simplicialOvercategoryRestrict ι (p := f) rfl) ↔
    IsInfinityLimit p c
  rw [isInfinityLimit_iff_isLimitCone]
  have hc : overcategoryConeDiagram p c' = f := by
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := yonedaEquiv.symm c
    let m := v ≫ (simplicialOvercategoryIsoShared p).hom
    let e := (simplicialJoinUnderRightAdjunction K).homEquiv (Δ[0] : SSet.{u}) (Under.mk p)
    let t : (simplicialJoinUnderRight K).obj (Δ[0] : SSet.{u}) ⟶ Under.mk p := e.symm m
    have ht : t.right = (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) v).val :=
      simplicialOvercategoryIsoShared_homEquiv p v
    have hv : (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) v).val = f := by
      rw [show (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) v).val =
        (simplicialOvercategoryVertexEquiv p c).val from
          (simplicialOvercategoryVertexEquiv_apply_val p c).symm]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
    have hv₀ : (e t).app (op ⦋0⦌) (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = c' :=
      (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p ↦
        z.app (op ⦋0⦌) (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) (e.apply_symm_apply m)).trans
        (congrArg ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌))
          (yonedaEquiv_symm_app_id c))
    have hR : ((e t).app (op ⦋0⦌) (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right = t.right := by
      rw [show ((e t).app _ (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right =
        simplicialJoinBifunctor.map (yonedaEquiv.symm (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ
          𝟙 K) ≫ t.right from
            simplicialJoinUnderRight_homEquiv_app_right t (op ⦋0⦌) (yonedaEquiv (𝟙 _))]
      let r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C := t.right
      change simplicialJoinBifunctor.map
        (yonedaEquiv.symm (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ 𝟙 K) ≫ r = r
      rw [Equiv.symm_apply_apply, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
    exact (overcategoryConeDiagram_eq_right p c').trans
      ((congrArg Under.Hom.right hv₀.symm).trans (hR.trans (ht.trans hv)))
  change _ ↔ LeanFormalizations.Quasicategories.IsFinal _ c'
  rw [isFinal_iff_rlp_leftJoinExtensionsProjection, ← iteratedOvercategoryIso_hom_comp_restrict]
  let W : MorphismProperty SSet.{u} := (monomorphisms SSet.{u}).rlp
  change W _ ↔ W ((iteratedOvercategoryIso p c').hom ≫
    leftJoinExtensionsRestrict ι (overcategoryConeDiagram p c') ≫
    eqToHom (congrArg leftJoinExtensions (simplicialJoinInr_overcategoryConeDiagram p c')))
  refine (W.arrow_mk_iso_iff (Arrow.isoMk (simplicialOvercategoryIsoShared f)
    (simplicialOvercategoryIsoShared p) (simplicialOvercategoryRestrict_isoShared ι f).symm)).trans ?_
  symm
  refine (W.cancel_left_of_respectsIso (iteratedOvercategoryIso p c').hom _).trans
    ((W.cancel_right_of_respectsIso _ _).trans ?_)
  rw [hc]
  rfl

end

end HigherToposTheory.SimplicialObjectRestriction
