module

public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import all HigherToposTheory.Chapter7.CoherentNerveMonomorphisms

/-!
# Anodyne maps as monomorphisms of the opposite of `Cat∞`

Let `i : A ⟶ B` be an anodyne map from an ∞-category to a Kan complex, for example the inclusion of
`Δ¹` in the walking isomorphism. Restriction along `i` is the inclusion of a union of path
components `Map(B, T) ⟶ Map(A, T)` for every ∞-category `T`. So the edge of `Cat∞ᵒᵖ` from `B` to `A`
that `i` defines is a monomorphism (`isMonomorphism_ambientOpposite_of_anodyne`). The criterion for
monomorphisms in the coherent nerve of a simplicial category is
`isMonomorphism_of_coherentNerveEdgeOfPoint_of_boundary`.
-/

public section

open CategoryTheory MorphismProperty Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory homMk_surjective
  homMk_comp)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Monomorphisms of a coherent nerve -/

/-- For a Kan fibration `X ⟶ Y` and a map from `X` to a constant simplicial set, the vertices of `Y`
which lift to a vertex of `X` over `s` form a union of components. -/
private theorem exists_lift_iff_of_component {X Y S : SSet.{u}} (j : X ⟶ Y)
    [HomotopicalAlgebra.Fibration j] (hS : IsConstantSSet S) (gX : X ⟶ S) (s : S _⦋0⦌)
    (y y' : Y _⦋0⦌) (hy : π₀.mk y = π₀.mk y') :
    (∃ x, j.app (op ⦋0⦌) x = y ∧ gX.app (op ⦋0⦌) x = s) ↔
      ∃ x, j.app (op ⦋0⦌) x = y' ∧ gX.app (op ⦋0⦌) x = s := by
  have hedge {Z : SSet.{u}} (hZ : IsConstantSSet Z) {z z' : Z _⦋0⦌} (e : Edge z z') : z = z' :=
    e.src_eq.symm.trans ((hZ _ _ _).trans e.tgt_eq)
  have h₁ {Z : SSet.{u}} {z z' : Z _⦋0⦌} (e : Edge z z') :
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.src_eq
  have h₀ {Z : SSet.{u}} {z z' : Z _⦋0⦌} (e : Edge z z') :
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z' := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  have ha₁ : anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
  have ha₀ : anodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    convert anodyneExtensions_last.{u} 1 using 1
    rw [CosimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
    rfl
  have ends (l : (Δ[1] : SSet.{u}) ⟶ X) {x x' : X _⦋0⦌}
      (hx : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x)
      (hx' : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const x') :
      gX.app (op ⦋0⦌) x = gX.app (op ⦋0⦌) x' := by
    refine hedge hS ((Edge.mk (SSet.yonedaEquiv l) ?_ ?_).map gX)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hx', SSet.yonedaEquiv_const]
  have hconst {Z : SSet.{u}} (l : (Δ[0] : SSet.{u}) ⟶ Z) : l = SSet.const (SSet.yonedaEquiv l) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [π₀.mk_eq_mk_iff] at hy
  induction hy with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | rel y y' h =>
    obtain ⟨e⟩ := h
    constructor
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨l, hl, hl₁⟩ := exists_lift_of_anodyne j ha₁ _ x (h₁ e)
      refine ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ l), ?_,
        (ends l hl₁ (hconst _)).symm.trans hx⟩
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, h₀, SSet.yonedaEquiv_const]
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨l, hl, hl₀⟩ := exists_lift_of_anodyne j ha₀ _ x (h₀ e)
      refine ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l), ?_,
        (ends l (hconst _) hl₀).trans hx⟩
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, h₁, SSet.yonedaEquiv_const]

/-- The map `∂Δ¹ ⟶ X` given by two vertices. -/
private def boundaryPair {X : SSet.{u}} (x x' : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X where
  app d := ↾fun s ↦ if (stdSimplex.asOrderHom s.1) 0 = 0 then
    (SSet.const (X := (Δ[1] : SSet.{u})) x).app d s.1 else
      (SSet.const (X := (Δ[1] : SSet.{u})) x').app d s.1
  naturality {d e} k := by
    apply ConcreteCategory.hom_ext
    intro s
    have hs : (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1)) 0 =
        (stdSimplex.asOrderHom s.1) 0 := by
      have key (j : Fin (d.unop.len + 1)) :
          stdSimplex.asOrderHom s.1 j = stdSimplex.asOrderHom s.1 0 := by
        rcases d with ⟨⟨n⟩⟩
        change s.1 j = s.1 0
        obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range s.1).1 s.property
        have hj : s.1 j ≠ i := fun h ↦ hi ⟨j, h⟩
        have h₀ : s.1 0 ≠ i := fun h ↦ hi ⟨0, h⟩
        fin_cases i <;> omega
      exact key _
    change (if (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1)) 0 = 0 then _ else _) =
      X.map k (if (stdSimplex.asOrderHom s.1) 0 = 0 then _ else _)
    rw [hs]
    split
    · exact ConcreteCategory.congr_hom ((SSet.const (X := (Δ[1] : SSet.{u})) x).naturality k) s.1
    · exact ConcreteCategory.congr_hom ((SSet.const (X := (Δ[1] : SSet.{u})) x').naturality k) s.1

/-- The fibers of a map with the lifting property for `∂Δ¹ ⟶ Δ¹` are connected or empty. -/
private theorem π₀_mk_eq_of_boundary {X Y : SSet.{u}} (j : X ⟶ Y)
    [HasLiftingProperty (boundary.{u} 1).ι j] {x x' : X _⦋0⦌}
    (h : j.app (op ⦋0⦌) x = j.app (op ⦋0⦌) x') : π₀.mk x = π₀.mk x' := by
  have sq : CommSq (boundaryPair x x') (boundary.{u} 1).ι j (SSet.const (j.app (op ⦋0⦌) x)) := by
    refine ⟨?_⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    change j.app d (if (stdSimplex.asOrderHom s.1) 0 = 0 then _ else _) = _
    split
    · exact ConcreteCategory.congr_hom (congr_app
        (SSet.const_comp (X := (Δ[1] : SSet.{u})) x j) d) s.1
    · refine (ConcreteCategory.congr_hom (congr_app
        (SSet.const_comp (X := (Δ[1] : SSet.{u})) x' j) d) s.1).trans ?_
      rw [← h]
      rfl
  have hl : (boundary.{u} 1).ι ≫ sq.lift = boundaryPair x x' := sq.fac_left
  have hv (i : Fin 2) : (SSet.const (X := (Δ[0] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ sq.lift =
        SSet.const (if i = 0 then x else x') := by
    rw [SSet.const_comp]
    congr 1
    have hi : (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
        (boundary.{u} 1).obj (op ⦋0⦌) := by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨if i = 0 then 1 else 0, by
        rintro ⟨j, hj⟩
        change i = (if i = 0 then 1 else 0) at hj
        fin_cases i <;> contradiction⟩
    have hc (z : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
        (SSet.const z : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) t = z := by
      change X.map (⦋0⦌.const ⦋0⦌ 0).op z = z
      rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      rfl
    refine (ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) ⟨_, hi⟩).trans ?_
    fin_cases i
    · exact hc x (stdSimplex.obj₀Equiv.symm 0)
    · exact hc x' (stdSimplex.obj₀Equiv.symm 1)
  refine π₀.sound (Edge.mk (SSet.yonedaEquiv sq.lift) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const x)
    refine Eq.trans ?_ (hv 0)
    congr 1
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const x')
    refine Eq.trans ?_ (hv 1)
    congr 1
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl

/-- A Kan fibration with the lifting property for `∂Δⁿ ⟶ Δⁿ`, `n ≥ 1`, is a trivial fibration onto a
union of components. -/
private theorem rlp_pullback_lift_of_components {X Y S T : SSet.{u}} (j : X ⟶ Y)
    [HomotopicalAlgebra.Fibration j]
    (hj : ∀ n : ℕ, HasLiftingProperty (boundary.{u} (n + 1)).ι j) (hS : IsConstantSSet S)
    {gX : X ⟶ S} {gY : Y ⟶ T} {b : S ⟶ T} (w : j ≫ gY = gX ≫ b)
    (hsurj : ∀ s : S _⦋0⦌, ∃ x, gX.app (op ⦋0⦌) x = s)
    (hinj : ∀ y y' : Y _⦋0⦌, gY.app (op ⦋0⦌) y = gY.app (op ⦋0⦌) y' → π₀.mk y = π₀.mk y') :
    (monomorphisms SSet.{u}).rlp (pullback.lift j gX w) := by
  have hconst {Z : SSet.{u}} (l : (Δ[0] : SSet.{u}) ⟶ Z) :
      l = SSet.const (SSet.yonedaEquiv l) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t f} sq ↦ ?_⟩
  have h₁ : t ≫ j = (boundary.{u} n).ι ≫ f ≫ pullback.fst gY b := by
    rw [← Category.assoc, ← sq.w, Category.assoc, pullback.lift_fst]
  have h₂ : t ≫ gX = (boundary.{u} n).ι ≫ f ≫ pullback.snd gY b := by
    rw [← Category.assoc, ← sq.w, Category.assoc, pullback.lift_snd]
  obtain - | n := n
  · obtain ⟨x₀, hx₀⟩ := hsurj (SSet.yonedaEquiv (f ≫ pullback.snd gY b))
    have hy : gY.app (op ⦋0⦌) (j.app (op ⦋0⦌) x₀) =
        gY.app (op ⦋0⦌) (SSet.yonedaEquiv (f ≫ pullback.fst gY b)) := by
      refine (ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) x₀).trans
        ((congrArg (b.app (op ⦋0⦌)) hx₀).trans ?_)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
        pullback.condition]
    obtain ⟨x, hx, hs⟩ :=
      (exists_lift_iff_of_component j hS gX _ _ _ (hinj _ _ hy)).1 ⟨x₀, rfl, hx₀⟩
    refine CommSq.HasLift.mk' ⟨SSet.const x, ?_, ?_⟩
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      have h : (boundary.{u} 0).obj d = (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj d := by
        rw [SSet.boundary_zero]
      exact (h.le z.property).elim
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.const_comp, hx, ← hconst]
      · rw [Category.assoc, pullback.lift_snd, SSet.const_comp, hs, ← hconst]
  · have := hj n
    let l := (CommSq.mk h₁).lift
    have hl₁ : (boundary.{u} (n + 1)).ι ≫ l = t := (CommSq.mk h₁).fac_left
    have hl₂ : l ≫ j = f ≫ pullback.fst gY b := (CommSq.mk h₁).fac_right
    refine CommSq.HasLift.mk' ⟨l, hl₁, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hl₂]
    · rw [Category.assoc, pullback.lift_snd]
      let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by
        rw [mem_boundary_iff_notMem_range]
        exact ⟨1, by
          rintro ⟨i, hi⟩
          exact (Fin.zero_ne_one : (0 : Fin (n + 2)) ≠ 1) hi⟩⟩
      have hv : SSet.const v ≫ (boundary.{u} (n + 1)).ι =
          stdSimplex.map (⦋0⦌.const ⦋n + 1⦌ 0) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        rfl
      apply SSet.yonedaEquiv.injective
      apply hS.injective (⦋0⦌.const ⦋n + 1⦌ 0)
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← hv, Category.assoc,
        Category.assoc, ← h₂, ← hl₁, Category.assoc]

/-- **Monomorphisms of a coherent nerve.** Let `C` be a simplicial category whose mapping objects
are Kan complexes and `u : b → c` a morphism of `C`. If for all `a` composition with `u` is a Kan
fibration `Map(a, b) → Map(a, c)` whose fibers are empty or contractible, then `u` is a
monomorphism of the coherent nerve of `C`. -/
theorem isMonomorphism_of_coherentNerveEdgeOfPoint_of_boundary {C : SmallSimplicialCategory.{u}}
    [(simplicialNerveFunctor.obj C).Quasicategory]
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (hfib : ∀ a : C, HomotopicalAlgebra.Fibration (enrichedHomPostcompose a u))
    (hbd : ∀ (a : C) (n : ℕ),
      HasLiftingProperty (boundary.{u} (n + 1)).ι (enrichedHomPostcompose a u))
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = (coherentNerveEdgeOfPoint u).val) :
    IsMonomorphism e := by
  let E : Cat.{u, u} := Cat.of (ComponentCategory.{u} C)
  let F : C ⟶ discreteSimplicialCategory E := componentsToDiscreteSimplicial (𝟭 _)
  have hF (x y : C) : HomotopicalAlgebra.Fibration (F.map x y) :=
    have := hC x y
    fibration_of_isConstantSSet (isConstantSSet_discreteSimplicialHom _ _) _
  obtain ⟨-, hN', hp⟩ := simplicialNerveMap_innerFibration_between_quasicategories F hC
    kanComplex_discreteSimplicialHom hF
  have hval {x y : C} (v : (x ⟶[SSet.{u}] y) _⦋0⦌) :
      (F.map x y).app (op ⦋0⦌) v = π₀.mk v := by
    change π₀.mk ((x ⟶[SSet.{u}] y).map (⦋0⦌.const ⦋0⦌ 0).op v) = π₀.mk v
    rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have hw (a : C) := (enrichedHomPostcompose_commSq F a u).w
  have hrlp (a : C) : (monomorphisms SSet.{u}).rlp
      (pullback.lift (enrichedHomPostcompose a u) (F.map a b) (hw a)) := by
    have := hfib a
    refine rlp_pullback_lift_of_components _ (hbd a) (isConstantSSet_discreteSimplicialHom _ _)
      (hw a) ?_ ?_
    · intro s
      obtain ⟨v, hv⟩ := π₀.mk_surjective s
      exact ⟨v, (hval v).trans hv⟩
    · intro v w h
      exact (hval v).symm.trans (h.trans (hval w))
  have hcart : IsPCartesianEdge (simplicialNerveFunctor.map F) (SSet.yonedaEquiv.symm e.edge) := by
    rw [he]
    refine (isPCartesianEdge_coherentNerveEdgeOfPoint_iff F hC kanComplex_discreteSimplicialHom
      hF u).2 fun a ↦ ?_
    have := hF a c
    have := hC a b
    have := hC a c
    have := kanComplex_discreteSimplicialHom (F.obj a) (F.obj b)
    have := kanComplex_discreteSimplicialHom (F.obj a) (F.obj c)
    refine (isHomotopyCartesian_iff_of_fibration ⟨hw a⟩).2 ?_
    have := kanFibration_pullback_snd (F.map a c)
      (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c))
    have : (pullback (F.map a c) (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c))).KanComplex :=
      HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd _ _)
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (hrlp a)
  refine hcart.isMonomorphism ?_
  -- the image of `u` in the homotopy category is a monomorphism
  let u₀ : (b ⟶[SSet.{u}] c) _⦋0⦌ := SSet.unitHomEquiv _ u
  let g : SimplicialComponents.of.{u} b ⟶ SimplicialComponents.of.{u} c :=
    SimplicialComponents.homMk u₀
  have hinj {a : C} (p q : (a ⟶[SSet.{u}] b) _⦋0⦌)
      (h : π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) p) =
        π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) q)) : π₀.mk p = π₀.mk q := by
    have := hfib a
    have : HasLiftingProperty (boundary.{u} 1).ι (enrichedHomPostcompose a u) := hbd a 0
    obtain ⟨r, hr, hr'⟩ := (exists_lift_iff_of_component (enrichedHomPostcompose a u)
      (isConstantSSet_discreteSimplicialHom _ _) (F.map a b) ((F.map a b).app _ p) _ _ h).1
        ⟨p, rfl, rfl⟩
    exact ((hval r).symm.trans (hr'.trans (hval p))).symm.trans (π₀_mk_eq_of_boundary _ hr)
  have hpost {a : C} (r : (a ⟶[SSet.{u}] b) _⦋0⦌) : (enrichedHomPostcompose a u).app (op ⦋0⦌) r =
      (eComp SSet.{u} a b c).app (op ⦋0⦌) (r, u₀) := by
    rw [enrichedHomPostcompose_formula]
    rfl
  have hg : Mono g := by
    refine ⟨fun {a} p q hpq ↦ ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a' : C, a = SimplicialComponents.of.{u} a' :=
      ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := homMk_surjective (C := C) a b p
    obtain ⟨q, rfl⟩ := homMk_surjective (C := C) a b q
    replace hpq := (homMk_comp p u₀).symm.trans (hpq.trans (homMk_comp q u₀))
    exact hinj p q ((congrArg π₀.mk (hpost p)).trans (hpq.trans (congrArg π₀.mk (hpost q)).symm))
  let q : simplicialNerveFunctor.obj (discreteSimplicialCategory E) ⟶ nerve E :=
    (discreteSimplicialNerveIso E).inv
  have : InnerFibration q := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  refine IsPCartesianEdge.isMonomorphism (p := q) (isCartesianEdge_of_isIso q _) ?_
  refine isMonomorphism_of_edge_eq g _ ?_
  have h₁ : (e.map (simplicialNerveFunctor.map F)).edge =
      discreteNerveChain (ComposableArrows.mk₁ g) := by
    rw [← coherentNerveEdge_discrete g ((coherentNerveEdgeOfPoint u).map F) (by
      refine (coherentNerveEdgeEquiv_naturality F _).trans ?_
      rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
      exact hval u₀)]
    change _ = SSet.yonedaEquiv ((coherentNerveEdgeOfPoint u).val ≫ simplicialNerveFunctor.map F)
    rw [← he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  change q.app (op ⦋1⦌) (e.map (simplicialNerveFunctor.map F)).edge = _
  rw [h₁]
  have h₂ := ConcreteCategory.congr_hom
    (congr_app (discreteSimplicialNerveIso E).hom_inv_id (op ⦋1⦌)) (ComposableArrows.mk₁ g)
  rw [discreteSimplicialNerveIso_hom] at h₂
  exact h₂

/-! ### Restriction along an anodyne map into a Kan complex -/

private theorem rlp_pre_of_anodyne {A B Y : SSet.{u}} (i : A ⟶ B) (hi : anodyneExtensions i)
    [Y.KanComplex] : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Y) := by
  let (K : SSet.{u}) : (ihom K).IsRightAdjoint := (ihom.adjunction K).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
    i (terminal.from Y) terminalIsTerminal
  intro U V j hj
  have : Mono j := hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  apply (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  exact anodyneExtensions_pushoutObjObjι' P hi (terminal.from Y)
    (HomotopicalAlgebra.mem_fibrations _)

private theorem quasicategoryIsofibrations_pre {A B Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    [Y.Quasicategory] : quasicategoryIsofibrations ((MonoidalClosed.pre i).app Y) := by
  let (K : SSet.{u}) : (ihom K).IsRightAdjoint := (ihom.adjunction K).isRightAdjoint
  have : (⊤_ SSet.{u}).Quasicategory := by
    let : IsIso (terminal.from (⊤_ SSet.{u})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (quasicategory_iff_innerFibration _).2
      ((innerFibration_iff _).2 (innerFibrations.of_isIso _))
  exact quasicategoryIsofibrations_leibnizCotensor (quasicategoryIsofibrations_terminal_from Y)
    (Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
      i (terminal.from Y) terminalIsTerminal)

/-- Let `i : A ⟶ B` be an anodyne map into a Kan complex and `T` an ∞-category. The map
`Fun(B, T)^≃ ⟶ Fun(A, T)^≃` is a Kan fibration whose fibers are empty or contractible. -/
private theorem core_pre_of_anodyne {A B T : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : anodyneExtensions i) [B.KanComplex] [T.Quasicategory] :
    HomotopicalAlgebra.Fibration (equivalenceCoreMap ((MonoidalClosed.pre i).app T)) ∧
      ∀ n : ℕ, HasLiftingProperty (boundary.{u} (n + 1)).ι
        (equivalenceCoreMap ((MonoidalClosed.pre i).app T)) := by
  have : ((ihom A).obj T).Quasicategory := quasicategory_ihom _ _
  have : ((ihom B).obj T).Quasicategory := quasicategory_ihom _ _
  let q := equivalenceCoreMap ((MonoidalClosed.pre i).app T)
  have hq : HomotopicalAlgebra.Fibration q :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ (quasicategoryIsofibrations_pre i)
  refine ⟨hq, fun n ↦ ⟨fun {t f} sq ↦ ?_⟩⟩
  let K : SSet.{u} := equivalenceCore T
  have hK : K.KanComplex := kanComplex_equivalenceCore T
  let W : SSet.{u} := equivalenceCore ((ihom B).obj T)
  have hW : W.KanComplex := kanComplex_equivalenceCore _
  have hKB : ((ihom B).obj K).KanComplex := inferInstance
  let ι : K ⟶ T := (equivalenceCore T).ι
  have hι (Z : SSet.{u}) : Mono ((ihom Z).map ι) := inferInstance
  -- `W = Fun(B, T)^≃` is `Fun(B, T^≃)`
  obtain ⟨a, ha⟩ : ∃ a : W ⟶ (ihom B).obj K, a ≫ (ihom B).map ι = (equivalenceCore _).ι := by
    have : (B ⊗ W).KanComplex := by
      let : HomotopicalAlgebra.Fibration (terminalIsTerminal.from B) :=
        (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
      let : HomotopicalAlgebra.Fibration (snd B W) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2
          (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback
            (IsPullback.of_isLimit_binaryFan_of_isTerminal
              (CartesianMonoidalCategory.tensorProductIsBinaryProduct B W) terminalIsTerminal)
            ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
      exact HomotopicalAlgebra.isFibrant_of_fibration (snd B W)
    let e : B ⊗ W ⟶ T := MonoidalClosed.uncurry (equivalenceCore ((ihom B).obj T)).ι
    refine ⟨MonoidalClosed.curry ((equivalenceCoreLiftEquiv _ T).symm e), ?_⟩
    rw [← MonoidalClosed.curry_natural_right]
    exact (congrArg _ ((equivalenceCoreLiftEquiv _ T).apply_symm_apply e)).trans
      (MonoidalClosed.curry_uncurry _)
  let b : (ihom B).obj K ⟶ W := (equivalenceCoreLiftEquiv _ _).symm ((ihom B).map ι)
  have hb : b ≫ (equivalenceCore _).ι = (ihom B).map ι :=
    (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
  have hqι : q ≫ (equivalenceCore _).ι = (equivalenceCore _).ι ≫ (MonoidalClosed.pre i).app T :=
    equivalenceCoreMap_ι _
  have hnat : (ihom B).map ι ≫ (MonoidalClosed.pre i).app T =
      (MonoidalClosed.pre i).app K ≫ (ihom A).map ι := (MonoidalClosed.pre i).naturality ι
  -- `f` lifts to `W`, because it does so at a vertex
  obtain ⟨f', hf'⟩ : ∃ f' : (Δ[n + 1] : SSet.{u}) ⟶ W, f' ≫ q = f := by
    let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨0, by
        rintro ⟨i, hi⟩
        exact (Fin.last_pos.ne' : (Fin.last (n + 1)) ≠ 0) hi⟩⟩
    have hv : SSet.const v ≫ (boundary.{u} (n + 1)).ι =
        stdSimplex.map (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1))) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      rfl
    obtain ⟨l, hl, -⟩ := exists_lift_of_anodyne q (anodyneExtensions_last (n + 1)) f
      (t.app _ v) (by
        rw [← hv, Category.assoc, ← sq.w, ← Category.assoc, SSet.const_comp, SSet.const_comp])
    exact ⟨l, hl⟩
  have hlift := rlp_pre_of_anodyne (Y := K) i hi (boundary.{u} (n + 1)).ι
    (inferInstanceAs (Mono (boundary.{u} (n + 1)).ι))
  have sq' : CommSq (t ≫ a) (boundary.{u} (n + 1)).ι ((MonoidalClosed.pre i).app K)
      (f' ≫ a ≫ (MonoidalClosed.pre i).app K) := by
    refine ⟨?_⟩
    rw [← cancel_mono ((ihom A).map ι)]
    simp only [Category.assoc]
    rw [← hnat, reassoc_of% ha, ← hqι, reassoc_of% hf', reassoc_of% sq.w]
  refine CommSq.HasLift.mk' ⟨sq'.lift ≫ b, ?_, ?_⟩
  · rw [← cancel_mono (equivalenceCore _).ι, Category.assoc, Category.assoc, hb,
      reassoc_of% sq'.fac_left, ha]
  · rw [← cancel_mono (equivalenceCore _).ι, Category.assoc, Category.assoc, hqι,
      reassoc_of% hb, hnat, reassoc_of% sq'.fac_right, ← hnat, reassoc_of% ha, ← hqι,
      reassoc_of% hf']

/-! ### Inverting an edge is a property -/

private theorem enrichedHomPrecompose_homInclusion (T : SmallQuasicategory.{u})
    {A B : SmallQuasicategory.{u}} (i : A.1 ⟶ B.1) :
    enrichedHomPostcompose (C := ambientOppositeQuasicategories.{u}) (op T)
        (b := op B) (c := op A) (catInfinity.homPointEquiv A B i) ≫
        catInfinity.homInclusion A T =
      catInfinity.homInclusion B T ≫
        (MonoidalClosed.pre ((SSet.uliftFunctor.{u + 1, u}).map i)).app (catInfinity.lift T) := by
  let L : SmallQuasicategory.{u} → SSet.{u + 1} := catInfinity.lift
  let v := catInfinity.homPointEquiv A B i
  let hB := catInfinity.homInclusion B T
  have hβ : (ρ_ (B ⟶[SSet.{u + 1}] T)).inv ≫ (B ⟶[SSet.{u + 1}] T) ◁ v ≫ (β_ _ _).hom =
      (λ_ _).inv ≫ v ▷ _ := by
    rw [BraidedCategory.braiding_naturality_right, ← Category.assoc]
    congr 1
  calc
    _ = (ρ_ (B ⟶[SSet.{u + 1}] T)).inv ≫ (B ⟶[SSet.{u + 1}] T) ◁ v ≫ (β_ _ _).hom ≫
        eComp SSet.{u + 1} A B T ≫ catInfinity.homInclusion A T := by
      refine (congrArg (· ≫ catInfinity.homInclusion A T)
        (enrichedHomPostcompose_formula (C := ambientOppositeQuasicategories.{u}) (op T)
          (b := op B) (c := op A) v)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = (λ_ _).inv ≫ v ▷ _ ≫ eComp SSet.{u + 1} A B T ≫ catInfinity.homInclusion A T := by
      rw [reassoc_of% hβ]
    _ = (λ_ _).inv ≫ (MonoidalClosed.curry' ((SSet.uliftFunctor.{u + 1, u}).map i) ⊗ₘ hB) ≫
        MonoidalClosed.comp (L A) (L B) (L T) := by
      rw [catInfinity.eComp_homInclusion, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, catInfinity.homPointEquiv_homInclusion]
    _ = _ := by
      rw [tensorHom_def', Category.assoc, MonoidalClosed.curry'_whiskerRight_comp,
        MonoidalCategory.id_whiskerLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rfl

private theorem eq_comp_of_cores' {M N M' N' F G : SSet.{u}} (eM : M ≅ M') (eN : N ≅ N')
    {k : M ⟶ N} {k' : M' ⟶ N'} {a : M' ⟶ F} {b : N' ⟶ G} {r : F ⟶ G} {i : M ⟶ F} {j : N ⟶ G}
    [Mono j] (hi : eM.hom ≫ a = i) (hj : eN.hom ≫ b = j) (h : k ≫ j = i ≫ r)
    (h' : a ≫ r = k' ≫ b) : k = eM.hom ≫ k' ≫ eN.inv := by
  rw [← cancel_mono j, h, ← hi, ← hj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h']

private theorem hasLiftingProperty_boundary_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ)
    [hp : HasLiftingProperty (boundary.{u} n).ι p] :
    HasLiftingProperty (boundary.{u + 1} n).ι ((SSet.uliftFunctor.{u + 1, u}).map p) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let eB : L.obj (boundary.{u} n : SSet.{u}) ≅ (boundary.{u + 1} n : SSet.{u + 1}) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
        invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let e : Arrow.mk (L.map (boundary.{u} n).ι) ≅ Arrow.mk (boundary.{u + 1} n).ι :=
    Arrow.isoMk eB (uliftStdIso.{u, u + 1} ⦋n⦌) rfl
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).mp
  refine ⟨fun {f g} sq ↦ ?_⟩
  have down : CommSq (ff.preimage f) (boundary.{u} n).ι p (ff.preimage g) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
  obtain ⟨l⟩ := (hp.sq_hasLift down).exists_lift
  refine CommSq.HasLift.mk' ⟨L.map l.l, ?_, ?_⟩
  · rw [← Functor.map_comp, l.fac_left, ff.map_preimage]
  · rw [← Functor.map_comp, l.fac_right, ff.map_preimage]

/-- Let `i : A ⟶ B` be an anodyne map from an ∞-category to a Kan complex, for example the
inclusion of `Δ¹` in the walking isomorphism. In the opposite of `Cat∞` the edge from `B` to `A`
defined by `i` is a monomorphism: a functor `A ⟶ T` extends to `B` in at most one way. -/
theorem isMonomorphism_ambientOpposite_of_anodyne {A B : SmallQuasicategory.{u}}
    (i : A.1 ⟶ B.1) [Mono i] (hi : anodyneExtensions i) [B.1.KanComplex]
    {x y : ambientOppositeCatInfinity.{u} _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = (coherentNerveEdgeOfPoint
      (C := ambientOppositeQuasicategories.{u}) (b := op B) (c := op A)
        (catInfinity.homPointEquiv A B i)).val) :
    IsMonomorphism e := by
  let k (T : SmallQuasicategory.{u}) := equivalenceCoreMap ((MonoidalClosed.pre i).app T.1)
  let eB (T : SmallQuasicategory.{u}) := catInfinity.homIsoULiftEquivalenceCore B T
  let eA (T : SmallQuasicategory.{u}) := catInfinity.homIsoULiftEquivalenceCore A T
  have hiso (T : SmallQuasicategory.{u}) :
      enrichedHomPostcompose (C := ambientOppositeQuasicategories.{u}) (op T)
        (b := op B) (c := op A) (catInfinity.homPointEquiv A B i) =
        (eB T).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (k T) ≫ (eA T).inv := by
    refine eq_comp_of_cores' (eB T) (eA T)
      (catInfinity.homIsoULiftEquivalenceCore_hom_comp B T)
      (catInfinity.homIsoULiftEquivalenceCore_hom_comp A T)
      (enrichedHomPrecompose_homInclusion T i) ?_
    rw [Category.assoc, ← simplicialULiftExpComparison_pre,
      ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      equivalenceCoreMap_ι]
  refine isMonomorphism_of_coherentNerveEdgeOfPoint_of_boundary
    (C := ambientOppositeQuasicategories.{u}) (b := op B) (c := op A)
    (fun a b ↦ ambientOppositeQuasicategories_kanComplex a b)
    (catInfinity.homPointEquiv A B i) (fun T ↦ ?_) (fun T n ↦ ?_) e he
  · have := T.unop.2
    have := (core_pre_of_anodyne (T := T.unop.1) i hi).1
    have := SplitUniverseQuillen.fibration_ulift.{u, u + 1} (k T.unop)
    exact (hiso T.unop) ▸ (inferInstance : HomotopicalAlgebra.Fibration
      ((eB T.unop).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (k T.unop) ≫ (eA T.unop).inv))
  · have := T.unop.2
    have := (core_pre_of_anodyne (T := T.unop.1) i hi).2 n
    have : HasLiftingProperty (boundary.{u + 1} (n + 1)).ι
        ((SSet.uliftFunctor.{u + 1, u}).map (k T.unop)) := hasLiftingProperty_boundary_ulift _ _
    exact (hiso T.unop) ▸ (inferInstance : HasLiftingProperty (boundary.{u + 1} (n + 1)).ι
      ((eB T.unop).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (k T.unop) ≫ (eA T.unop).inv))

end

end HigherToposTheory
