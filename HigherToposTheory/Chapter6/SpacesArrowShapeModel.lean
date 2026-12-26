module

public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
public import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
import all HigherToposTheory.Chapter5.SpacesCotensorPoints
import all HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import HigherToposTheory.Chapter2.HomotopyExtensionLifting
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Strict Kan left-fibration model for arrow-shape limits in `spaces.{u}`

For a morphism `p : X ⟶ Y` between Kan complexes (`[X.KanComplex] [Y.KanComplex]`), we construct
a strict left fibration `arrowFiberProj p : arrowFiberModel p ⟶ Δ[1]` whose fiber over `0` is `X`,
whose fiber over `1` is `Y`, and whose space of sections over any `π : S ⟶ Δ[1]` with `S₀ := π⁻¹(0)`
is canonically isomorphic to `X^{S₀} ×_{Y^{S₀}} Y^S`.

For `e : Edge (spaces.ofKan X) (spaces.ofKan Y)` with `p = (spacesHom e).hom`, we construct a
covariant equivalence `Φ : pullback proj (yonedaEquiv.symm e.edge) ⟶ arrowFiberModel (ulift p)`
over `Δ[1]`, which by `sectionEquivalence_of_leftFibrationVertexFibres` induces a natural bijection
`π₀(lim (π ≫ e)) ≃ π₀(X^{S₀} ×_{Y^{S₀}} Y^S)` compatible with all shape maps over `Δ[1]`,
basepoint cones `constEdgeCone`, and evaluations `edgeConeEval`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open MorphismProperty LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory.RelativeHomotopySequence

universe u

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Strict left fibration `arrowFiberModel p ⟶ Δ[1]` -/

section ArrowFiberModel

/-- An `m`-simplex of `arrowFiberModel p` consists of a base simplex `α : Δ[m] ⟶ Δ[1]`, a simplex
`y ∈ Y _⦋m⦌`, and a compatible family of lifts `x` into `X` on all subsimplices mapped to `0`. -/
structure ArrowFiberSimplex {X Y : SSet.{u}} (p : X ⟶ Y) (m : SimplexCategoryᵒᵖ) where
  base : (Δ[1] : SSet.{u}).obj m
  y : Y.obj m
  x : ∀ (k : SimplexCategory) (θ : k ⟶ m.unop),
    (∀ i : Fin (k.len + 1), stdSimplex.asOrderHom base (θ.toOrderHom i) = 0) → X.obj (op k)
  x_nat : ∀ {k k' : SimplexCategory} (φ : k' ⟶ k) (θ : k ⟶ m.unop)
    (h : ∀ i : Fin (k.len + 1), stdSimplex.asOrderHom base (θ.toOrderHom i) = 0),
    x k' (φ ≫ θ) (fun i ↦ h (φ.toOrderHom i)) = X.map φ.op (x k θ h)
  comm : ∀ (k : SimplexCategory) (θ : k ⟶ m.unop)
    (h : ∀ i : Fin (k.len + 1), stdSimplex.asOrderHom base (θ.toOrderHom i) = 0),
    p.app (op k) (x k θ h) = Y.map θ.op y

theorem ArrowFiberSimplex.ext {X Y : SSet.{u}} {p : X ⟶ Y} {m : SimplexCategoryᵒᵖ}
    {s t : ArrowFiberSimplex p m} (hbase : s.base = t.base) (hy : s.y = t.y)
    (hx : ∀ (k : SimplexCategory) (θ : k ⟶ m.unop)
      (hs : ∀ i, stdSimplex.asOrderHom s.base (θ.toOrderHom i) = 0)
      (ht : ∀ i, stdSimplex.asOrderHom t.base (θ.toOrderHom i) = 0),
      s.x k θ hs = t.x k θ ht) : s = t := by
  cases s; cases t
  dsimp only at hbase hy hx
  subst hbase hy
  congr
  funext k θ h
  exact hx k θ h h

/-- The strict left fibration model `arrowFiberModel p` over `Δ[1]` associated to `p : X ⟶ Y`. -/
def arrowFiberModel {X Y : SSet.{u}} (p : X ⟶ Y) : SSet.{u} where
  obj m := ArrowFiberSimplex p m
  map {m m'} ψ := TypeCat.ofHom fun s ↦
    { base := (Δ[1] : SSet.{u}).map ψ s.base
      y := Y.map ψ s.y
      x := fun k θ h ↦ s.x k (θ ≫ ψ.unop) h
      x_nat := fun φ θ h ↦ by
        have := s.x_nat φ (θ ≫ ψ.unop) h
        simpa only [Category.assoc] using this
      comm := fun k θ h ↦ by
        have := s.comm k (θ ≫ ψ.unop) h
        simpa only [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] using this }
  map_id m := by
    ext s
    apply ArrowFiberSimplex.ext
    · change (Δ[1] : SSet.{u}).map (𝟙 m) s.base = s.base; simp
    · change Y.map (𝟙 m) s.y = s.y; simp
    · intro k θ hs ht
      change s.x k (θ ≫ 𝟙 m.unop) _ = s.x k θ _
      simp
  map_comp {m₁ m₂ m₃} f g := by
    ext s
    apply ArrowFiberSimplex.ext
    · change (Δ[1] : SSet.{u}).map (f ≫ g) s.base =
        (Δ[1] : SSet.{u}).map g ((Δ[1] : SSet.{u}).map f s.base)
      simp
    · change Y.map (f ≫ g) s.y = Y.map g (Y.map f s.y)
      simp
    · intro k θ hs ht
      change s.x k (θ ≫ g.unop ≫ f.unop) _ = s.x k ((θ ≫ g.unop) ≫ f.unop) _
      simp only [Category.assoc]

/-- The projection `arrowFiberModel p ⟶ Δ[1]`. -/
def arrowFiberProj {X Y : SSet.{u}} (p : X ⟶ Y) : arrowFiberModel p ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun s ↦ s.base
  naturality _ _ _ := rfl

/-- The target projection `arrowFiberModel p ⟶ Y`. -/
def arrowFiberProjY {X Y : SSet.{u}} (p : X ⟶ Y) : arrowFiberModel p ⟶ Y where
  app _ := TypeCat.ofHom fun s ↦ s.y
  naturality _ _ _ := rfl

private theorem sset_comp_app {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (eq : f ≫ g = h) (m : SimplexCategoryᵒᵖ) (x : A.obj m) :
    g.app m (f.app m x) = h.app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app eq m) x

private theorem sset_naturality_app {A B : SSet.{u}} (f : A ⟶ B) {m m' : SimplexCategoryᵒᵖ}
    (ψ : m ⟶ m') (x : A.obj m) :
    f.app m' (A.map ψ x) = B.map ψ (f.app m x) := by
  simpa only [types_comp_apply] using ConcreteCategory.congr_hom (f.naturality ψ) x

private theorem sset_map_id_app {Z : SSet.{u}} {m : SimplexCategoryᵒᵖ} (z : Z.obj m) :
    Z.map (𝟙 m) z = z := by
  rw [Z.map_id]; rfl

private theorem pre_comp_app' {A B C Y : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.pre g).app Y ≫ (MonoidalClosed.pre f).app Y =
      (MonoidalClosed.pre (f ≫ g)).app Y := by
  apply uncurry_injective
  rw [uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre g).app Y), uncurry_pre_app,
    ← Category.id_comp ((MonoidalClosed.pre (f ≫ g)).app Y), uncurry_pre_app,
    ← Category.assoc, ← comp_whiskerRight]

private theorem yonedaEquiv_symm_map_eq {Z : SSet.{u}} {m m' : SimplexCategoryᵒᵖ}
    (ψ : m ⟶ m') (v : Z.obj m) :
    SSet.yonedaEquiv.symm (Z.map ψ v) = stdSimplex.map ψ.unop ≫ SSet.yonedaEquiv.symm v := by
  cases m with
  | op r =>
    cases m' with
    | op r' =>
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hMap : SSet.yonedaEquiv (stdSimplex.map ψ.unop) = stdSimplex.objEquiv.symm ψ.unop := by
        apply stdSimplex.ext; intro j; rfl
      rw [hMap]
      have hId : (Δ[r.len] : SSet.{u}).map ψ (SSet.yonedaEquiv (𝟙 (Δ[r.len] : SSet.{u}))) =
          stdSimplex.objEquiv.symm ψ.unop := by
        apply stdSimplex.ext; intro j; rfl
      have hTop : (SSet.yonedaEquiv.symm v).app (op r) (SSet.yonedaEquiv (𝟙 (Δ[r.len] : SSet.{u}))) = v := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rw [← hId, sset_naturality_app (SSet.yonedaEquiv.symm v) ψ, hTop]

private theorem asOrderHom_stdSimplex_map {m m' : SimplexCategoryᵒᵖ} (ψ : m ⟶ m')
    (α : (Δ[1] : SSet.{u}).obj m) (i : Fin (m'.unop.len + 1)) :
    stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map ψ α) i =
      stdSimplex.asOrderHom α (ψ.unop.toOrderHom i) := rfl

private theorem δ_one_app_asOrderHom {m : SimplexCategory} (u : (Δ[0] : SSet.{u}).obj (op m))
    (i : Fin (m.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op m) u) i = 0 := by
  have hu : stdSimplex.asOrderHom u i = 0 := Fin.eq_zero _
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom u i) = 0
  rw [hu]; decide

private theorem δ_zero_app_asOrderHom {m : SimplexCategory} (u : (Δ[0] : SSet.{u}).obj (op m))
    (i : Fin (m.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op m) u) i = 1 := by
  have hu : stdSimplex.asOrderHom u i = 0 := Fin.eq_zero _
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (stdSimplex.asOrderHom u i) = 1
  rw [hu]; decide

/-- Characterization of lifts of a simplex of `S` to the strict `0`-fiber `S₀` of `π : S ⟶ Δ[1]`. -/
private theorem exists_unique_zeroFiber_lift {S₀ S : SSet.{u}} {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    {k : SimplexCategory} (s : S.obj (op k))
    (hs : ∀ i : Fin (k.len + 1), stdSimplex.asOrderHom (π.app (op k) s) i = 0) :
    ∃! t : S₀.obj (op k), ι₀.app (op k) t = s := by
  have hEq : SSet.yonedaEquiv.symm s ≫ π =
      stdSimplex.isTerminalObj₀.from (Δ[k.len] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hs i
  let tMap : (Δ[k.len] : SSet.{u}) ⟶ S₀ :=
    hPb.lift (SSet.yonedaEquiv.symm s) (stdSimplex.isTerminalObj₀.from _) hEq
  refine ⟨SSet.yonedaEquiv tMap, ?_, ?_⟩
  · dsimp only
    rw [← SSet.yonedaEquiv_comp, hPb.lift_fst, Equiv.apply_symm_apply]
  · intro t' ht'
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hPb.hom_ext
    · rw [hPb.lift_fst, SSet.yonedaEquiv_symm_comp, ht']
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 400000 in
/-- Universal property of `arrowFiberModel p ⟶ Δ[1]` for any pullback square presenting the
`0`-fiber `S₀` of `π : S ⟶ Δ[1]`. -/
def arrowFiberHomEquiv {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2))) :
    { φ : S ⟶ arrowFiberModel p // φ ≫ arrowFiberProj p = π } ≃
      { g : (S₀ ⟶ X) × (S ⟶ Y) // g.1 ≫ p = ι₀ ≫ g.2 } where
  toFun φ :=
    ⟨({ app := fun m ↦ TypeCat.ofHom fun t ↦
          (φ.1.app m (ι₀.app m t)).x m.unop (𝟙 m.unop) (by
            intro i
            have hBase : (φ.1.app m (ι₀.app m t)).base = π.app m (ι₀.app m t) :=
              sset_comp_app φ.2 m (ι₀.app m t)
            have hW : π.app m (ι₀.app m t) =
                (stdSimplex.δ (1 : Fin 2)).app m ((stdSimplex.isTerminalObj₀.from S₀).app m t) :=
              sset_comp_app hPb.w m t
            rw [hBase, hW]; exact δ_one_app_asOrderHom _ i)
        naturality := fun {m m'} ψ ↦ by
          ext t
          change ((φ.1.app m' (ι₀.app m' (S₀.map ψ t))).x m'.unop (𝟙 m'.unop) _) =
            X.map ψ ((φ.1.app m (ι₀.app m t)).x m.unop (𝟙 m.unop) _)
          have hNatι : ι₀.app m' (S₀.map ψ t) = S.map ψ (ι₀.app m t) :=
            sset_naturality_app ι₀ ψ t
          have hNatφ : φ.1.app m' (S.map ψ (ι₀.app m t)) =
              (arrowFiberModel p).map ψ (φ.1.app m (ι₀.app m t)) :=
            sset_naturality_app φ.1 ψ (ι₀.app m t)
          have h1 : ∀ (a b : ArrowFiberSimplex p m') (hab : a = b) (ha hb),
              a.x m'.unop (𝟙 m'.unop) ha = b.x m'.unop (𝟙 m'.unop) hb := by
            rintro a _ rfl ha hb; rfl
          rw [h1 _ _ (by rw [hNatι, hNatφ]) _ (by
            intro i
            have hBase : (φ.1.app m (ι₀.app m t)).base = π.app m (ι₀.app m t) :=
              sset_comp_app φ.2 m (ι₀.app m t)
            have hW : π.app m (ι₀.app m t) =
                (stdSimplex.δ (1 : Fin 2)).app m ((stdSimplex.isTerminalObj₀.from S₀).app m t) :=
              sset_comp_app hPb.w m t
            change stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map ψ (φ.1.app m (ι₀.app m t)).base) i = 0
            rw [asOrderHom_stdSimplex_map, hBase, hW]; exact δ_one_app_asOrderHom _ _)]
          change (φ.1.app m (ι₀.app m t)).x m'.unop (𝟙 m'.unop ≫ ψ.unop) _ = _
          have hNatX := (φ.1.app m (ι₀.app m t)).x_nat ψ.unop (𝟙 m.unop) (by
            intro i
            have hBase : (φ.1.app m (ι₀.app m t)).base = π.app m (ι₀.app m t) :=
              sset_comp_app φ.2 m (ι₀.app m t)
            have hW : π.app m (ι₀.app m t) =
                (stdSimplex.δ (1 : Fin 2)).app m ((stdSimplex.isTerminalObj₀.from S₀).app m t) :=
              sset_comp_app hPb.w m t
            rw [hBase, hW]; exact δ_one_app_asOrderHom _ i)
          simpa only [Category.id_comp, Category.comp_id, Quiver.Hom.op_unop] using hNatX },
      φ.1 ≫ arrowFiberProjY p), by
        ext m t
        cases m with
        | op k =>
          change p.app (op k) ((φ.1.app (op k) (ι₀.app (op k) t)).x k (𝟙 k) _) =
            (φ.1.app (op k) (ι₀.app (op k) t)).y
          have hc := (φ.1.app (op k) (ι₀.app (op k) t)).comm k (𝟙 k) (by
            intro i
            have hBase : (φ.1.app (op k) (ι₀.app (op k) t)).base = π.app (op k) (ι₀.app (op k) t) :=
              sset_comp_app φ.2 (op k) (ι₀.app (op k) t)
            have hW : π.app (op k) (ι₀.app (op k) t) =
                (stdSimplex.δ (1 : Fin 2)).app (op k) ((stdSimplex.isTerminalObj₀.from S₀).app (op k) t) :=
              sset_comp_app hPb.w (op k) t
            rw [hBase, hW]; exact δ_one_app_asOrderHom _ i)
          rw [op_id, sset_map_id_app] at hc
          exact hc⟩
  invFun g :=
    ⟨{ app := fun m ↦ TypeCat.ofHom fun s ↦
        { base := π.app m s
          y := g.1.2.app m s
          x := fun k θ h ↦
            have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map θ.op s)) i = 0 := fun i ↦ by
              rw [sset_naturality_app π θ.op s]; exact h i
            g.1.1.app (op k) (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose
          x_nat := fun {k k'} φ θ h ↦ by
            have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map θ.op s)) i = 0 := fun i ↦ by
              rw [sset_naturality_app π θ.op s]; exact h i
            have hπ' : ∀ i, stdSimplex.asOrderHom (π.app (op k') (S.map (φ ≫ θ).op s)) i = 0 := fun i ↦ by
              rw [sset_naturality_app π (φ ≫ θ).op s]; exact h (φ.toOrderHom i)
            let t := (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose
            have ht : ι₀.app (op k) t = S.map θ.op s :=
              (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose_spec
            let t' := (exists_unique_zeroFiber_lift hPb (S.map (φ ≫ θ).op s) hπ').exists.choose
            have ht' : ι₀.app (op k') t' = S.map (φ ≫ θ).op s :=
              (exists_unique_zeroFiber_lift hPb (S.map (φ ≫ θ).op s) hπ').exists.choose_spec
            have hEq : t' = S₀.map φ.op t := by
              apply (exists_unique_zeroFiber_lift hPb (S.map (φ ≫ θ).op s) hπ').unique ht'
              rw [sset_naturality_app ι₀ φ.op t, ht]
              simp only [op_comp, Functor.map_comp, types_comp_apply]
            change g.1.1.app (op k') t' = X.map φ.op (g.1.1.app (op k) t)
            rw [hEq, sset_naturality_app g.1.1 φ.op t]
          comm := fun k θ h ↦ by
            have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map θ.op s)) i = 0 := fun i ↦ by
              rw [sset_naturality_app π θ.op s]; exact h i
            let t := (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose
            have ht : ι₀.app (op k) t = S.map θ.op s :=
              (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose_spec
            change p.app (op k) (g.1.1.app (op k) t) = Y.map θ.op (g.1.2.app m s)
            have hg : p.app (op k) (g.1.1.app (op k) t) = g.1.2.app (op k) (ι₀.app (op k) t) :=
              sset_comp_app g.2 (op k) t
            rw [hg, ht, sset_naturality_app g.1.2 θ.op s] }
       naturality := fun {m m'} ψ ↦ by
        ext s
        apply ArrowFiberSimplex.ext
        · exact sset_naturality_app π ψ s
        · exact sset_naturality_app g.1.2 ψ s
        · intro k θ hs ht
          have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map (θ ≫ ψ.unop).op s)) i = 0 := fun i ↦ by
            rw [sset_naturality_app π (θ ≫ ψ.unop).op s]; exact ht i
          have hπ' : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map θ.op (S.map ψ s))) i = 0 := fun i ↦ by
            rw [sset_naturality_app π θ.op (S.map ψ s)]; exact hs i
          have hS : S.map θ.op (S.map ψ s) = S.map (θ ≫ ψ.unop).op s := by
            simp only [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop]
          change g.1.1.app (op k) _ = g.1.1.app (op k) _
          congr 1
          apply (exists_unique_zeroFiber_lift hPb (S.map (θ ≫ ψ.unop).op s) hπ).unique
          · rw [← hS]
            exact (exists_unique_zeroFiber_lift hPb (S.map θ.op (S.map ψ s)) hπ').exists.choose_spec
          · exact (exists_unique_zeroFiber_lift hPb (S.map (θ ≫ ψ.unop).op s) hπ).exists.choose_spec },
      by ext m s; rfl⟩
  left_inv φ := by
    apply Subtype.ext; ext m s
    apply ArrowFiberSimplex.ext
    · exact (sset_comp_app φ.2 m s).symm
    · rfl
    · intro k θ hs ht
      have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op k) (S.map θ.op s)) i = 0 := fun i ↦ by
        rw [sset_naturality_app π θ.op s]; exact hs i
      let t := (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose
      have htEq : ι₀.app (op k) t = S.map θ.op s :=
        (exists_unique_zeroFiber_lift hPb (S.map θ.op s) hπ).exists.choose_spec
      change (φ.1.app (op k) (ι₀.app (op k) t)).x k (𝟙 k) _ = (φ.1.app m s).x k θ ht
      have hNatφ : φ.1.app (op k) (S.map θ.op s) = (arrowFiberModel p).map θ.op (φ.1.app m s) :=
        sset_naturality_app φ.1 θ.op s
      have h1 : ∀ (a b : ArrowFiberSimplex p (op k)) (hab : a = b) (ha hb),
          a.x k (𝟙 k) ha = b.x k (𝟙 k) hb := by
        rintro a _ rfl ha hb; rfl
      rw [h1 _ _ (by rw [htEq, hNatφ]) _ (by intro i; exact ht i)]
      change (φ.1.app m s).x k (𝟙 k ≫ θ) _ = (φ.1.app m s).x k θ ht
      simp only [Category.id_comp]
  right_inv g := by
    apply Subtype.ext; apply Prod.ext
    · ext m t
      cases m with
      | op r =>
        have hIdS : S.map (𝟙 r).op (ι₀.app (op r) t) = ι₀.app (op r) t := by
          rw [op_id]; exact sset_map_id_app _
        have hπ : ∀ i, stdSimplex.asOrderHom (π.app (op r) (S.map (𝟙 r).op (ι₀.app (op r) t))) i = 0 := fun i ↦ by
          rw [hIdS, sset_comp_app hPb.w (op r) t]; exact δ_one_app_asOrderHom _ i
        have hEq : (exists_unique_zeroFiber_lift hPb (S.map (𝟙 r).op (ι₀.app (op r) t)) hπ).exists.choose = t := by
          apply (exists_unique_zeroFiber_lift hPb (S.map (𝟙 r).op (ι₀.app (op r) t)) hπ).unique
          · exact (exists_unique_zeroFiber_lift hPb _ hπ).exists.choose_spec
          · exact hIdS.symm
        change g.1.1.app (op r) _ = g.1.1.app (op r) t
        exact congrArg (g.1.1.app (op r)) hEq
    · ext m s; rfl

/-- Naturality of `arrowFiberHomEquiv` with respect to maps over `Δ[1]`. -/
theorem arrowFiberHomEquiv_naturality {X Y S₀ S S₀' S' : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    {ι₀' : S₀' ⟶ S'} {π' : S' ⟶ (Δ[1] : SSet.{u})}
    (hPb' : IsPullback ι₀' (stdSimplex.isTerminalObj₀.from S₀') π' (stdSimplex.δ (1 : Fin 2)))
    (w₀ : S₀' ⟶ S₀) (w : S' ⟶ S) (hw : w ≫ π = π') (hw₀ : w₀ ≫ ι₀ = ι₀' ≫ w)
    (φ : { φ : S ⟶ arrowFiberModel p // φ ≫ arrowFiberProj p = π }) :
    (arrowFiberHomEquiv p hPb' ⟨w ≫ φ.1, by rw [Category.assoc, φ.2, hw]⟩).1 =
      (w₀ ≫ (arrowFiberHomEquiv p hPb φ).1.1, w ≫ (arrowFiberHomEquiv p hPb φ).1.2) := by
  apply Prod.ext
  · ext m t
    change (φ.1.app m (w.app m (ι₀'.app m t))).x m.unop (𝟙 m.unop) _ =
      (φ.1.app m (ι₀.app m (w₀.app m t))).x m.unop (𝟙 m.unop) _
    have hEq : w.app m (ι₀'.app m t) = ι₀.app m (w₀.app m t) :=
      (sset_comp_app hw₀ m t).symm
    have h1 : ∀ (a b : ArrowFiberSimplex p m) (hab : a = b) (ha hb),
        a.x m.unop (𝟙 m.unop) ha = b.x m.unop (𝟙 m.unop) hb := by
      rintro a _ rfl ha hb; rfl
    exact h1 _ _ (congrArg (φ.1.app m) hEq) _ _
  · ext m s; rfl

/-- Evaluating a map `α : Δ[n] ⟶ Z` on a simplex `u ∈ Δ[n]_m` via its simplicial map `ψ : m ⟶ ⦋n⦌`. -/
private theorem stdSimplex_app_eq {Z : SSet.{u}} {n : ℕ} (α : (Δ[n] : SSet.{u}) ⟶ Z)
    {m : SimplexCategoryᵒᵖ} (θ : m.unop ⟶ ⦋n⦌) :
    α.app m (stdSimplex.objEquiv.symm θ) = Z.map θ.op (SSet.yonedaEquiv α) := by
  cases m with
  | op k =>
    have hId : (Δ[n] : SSet.{u}).map θ.op (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
        stdSimplex.objEquiv.symm θ := by
      apply stdSimplex.ext; intro r; rfl
    have hTop : α.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = SSet.yonedaEquiv α := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [← hId, sset_naturality_app α θ.op, hTop]

set_option maxHeartbeats 600000 in
/-- `arrowFiberProj p : arrowFiberModel p ⟶ Δ[1]` is a left fibration whenever `X` and `Y` are Kan
complexes. -/
theorem leftFibrations_arrowFiberProj {X Y : SSet.{u}} (p : X ⟶ Y)
    [X.KanComplex] [Y.KanComplex] : leftFibrations (arrowFiberProj p) := by
  rw [← isLeftFibration_iff_leftFibrations]
  intro n i hi
  constructor
  intro h α sq
  let α₀ : (Δ[1] : SSet.{u}) _⦋n + 1⦌ := SSet.yonedaEquiv α
  have hComm : h ≫ arrowFiberProj p = (SSet.horn (n + 1) i).ι ≫ α := sq.w
  have hBaseEq : ∀ (m : SimplexCategoryᵒᵖ) (u : (Λ[n + 1, i] : SSet.{u}).obj m),
      (h.app m u).base = (Δ[1] : SSet.{u}).map (stdSimplex.objEquiv u.1).op α₀ := fun m u ↦ by
    have hB : (h.app m u).base = α.app m u.1 := sset_comp_app hComm m u
    have hEq := stdSimplex_app_eq α (stdSimplex.objEquiv u.1)
    rw [Equiv.symm_apply_apply] at hEq
    exact hB.trans hEq
  by_cases hAllZero : stdSimplex.asOrderHom α₀ (Fin.last (n + 1)) = 0
  · -- Case 1: `α` is identically `0` on `Δ[n+1]`, so `h` lives entirely in the `0`-fiber `≅ X`.
    have hZero : ∀ j : Fin (n + 2), stdSimplex.asOrderHom α₀ j = 0 := fun j ↦
      le_antisymm ((stdSimplex.asOrderHom α₀).monotone (Fin.le_last j) |>.trans hAllZero.le)
        (Fin.zero_le _)
    have hBaseZero : ∀ (m : SimplexCategoryᵒᵖ) (u : (Λ[n + 1, i] : SSet.{u}).obj m)
        (j : Fin (m.unop.len + 1)), stdSimplex.asOrderHom (h.app m u).base j = 0 := fun m u j ↦ by
      rw [hBaseEq m u, asOrderHom_stdSimplex_map]; exact hZero _
    let hX : (Λ[n + 1, i] : SSet.{u}) ⟶ X :=
      { app := fun m ↦ TypeCat.ofHom fun u ↦ (h.app m u).x m.unop (𝟙 m.unop) (hBaseZero m u)
        naturality := fun {m m'} ψ ↦ by
          ext u
          change (h.app m' ((Λ[n + 1, i] : SSet.{u}).map ψ u)).x m'.unop (𝟙 m'.unop) _ =
            X.map ψ ((h.app m u).x m.unop (𝟙 m.unop) _)
          have hNat : h.app m' ((Λ[n + 1, i] : SSet.{u}).map ψ u) =
              (arrowFiberModel p).map ψ (h.app m u) := sset_naturality_app h ψ u
          have h1 : ∀ (a b : ArrowFiberSimplex p m') (hab : a = b) (ha hb),
              a.x m'.unop (𝟙 m'.unop) ha = b.x m'.unop (𝟙 m'.unop) hb := by
            rintro a _ rfl ha hb; rfl
          rw [h1 _ _ hNat _ (fun j ↦ hBaseZero m u (ψ.unop.toOrderHom j))]
          have hNatX := (h.app m u).x_nat ψ.unop (𝟙 m.unop) (hBaseZero m u)
          have hStep : (h.app m u).x m'.unop (𝟙 m'.unop ≫ ψ.unop)
              (fun j ↦ hBaseZero m u (ψ.unop.toOrderHom j)) =
              (h.app m u).x m'.unop (ψ.unop ≫ 𝟙 m.unop)
                (fun j ↦ hBaseZero m u (ψ.unop.toOrderHom j)) := rfl
          exact hStep.trans (by simpa only [Quiver.Hom.op_unop] using hNatX) }
    obtain ⟨lX, hlX⟩ := SSet.KanComplex.hornFilling (n := n) (i := i) hX
    let sTop : (arrowFiberModel p) _⦋n + 1⦌ :=
      { base := α₀
        y := p.app (op ⦋n + 1⦌) (SSet.yonedaEquiv lX)
        x := fun k θ _ ↦ X.map θ.op (SSet.yonedaEquiv lX)
        x_nat := fun φ θ _ ↦ by simp only [op_comp, Functor.map_comp, types_comp_apply]
        comm := fun k θ _ ↦ sset_naturality_app p θ.op (SSet.yonedaEquiv lX) }
    refine ⟨⟨SSet.yonedaEquiv.symm sTop, ?_, ?_⟩⟩
    · ext m u
      cases m with
      | op r =>
        let ψ : r ⟶ ⦋n + 1⦌ := stdSimplex.objEquiv u.1
        have hlApp : ((SSet.horn (n + 1) i).ι ≫ SSet.yonedaEquiv.symm sTop).app (op r) u =
            (arrowFiberModel p).map ψ.op sTop := by
          change (SSet.yonedaEquiv.symm sTop).app (op r) u.1 = _
          have hEq := stdSimplex_app_eq (SSet.yonedaEquiv.symm sTop) ψ
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hEq
          exact hEq
        have hlU : X.map ψ.op (SSet.yonedaEquiv lX) = hX.app (op r) u := by
          have hEq := stdSimplex_app_eq lX ψ
          rw [Equiv.symm_apply_apply] at hEq
          exact hEq.symm.trans (sset_comp_app hlX.symm (op r) u)
        change ((SSet.horn (n + 1) i).ι ≫ SSet.yonedaEquiv.symm sTop).app (op r) u = h.app (op r) u
        rw [hlApp]
        apply ArrowFiberSimplex.ext
        · exact (hBaseEq (op r) u).symm
        · change Y.map ψ.op (p.app (op ⦋n + 1⦌) (SSet.yonedaEquiv lX)) = (h.app (op r) u).y
          rw [← sset_naturality_app p ψ.op (SSet.yonedaEquiv lX), hlU]
          have hc := (h.app (op r) u).comm r (𝟙 r) (hBaseZero (op r) u)
          rw [op_id, sset_map_id_app] at hc
          exact hc
        · intro k θ _ ht
          change X.map (θ ≫ ψ).op (SSet.yonedaEquiv lX) = (h.app (op r) u).x k θ ht
          rw [op_comp, Functor.map_comp, types_comp_apply, hlU]
          have hNatX := (h.app (op r) u).x_nat θ (𝟙 r) (hBaseZero (op r) u)
          change X.map θ.op ((h.app (op r) u).x r (𝟙 r) (hBaseZero (op r) u)) =
            (h.app (op r) u).x k θ ht
          rw [← hNatX]
          congr 1; exact Category.comp_id θ
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  · -- Case 2: `α(n+1) = 1`, so every `0`-subsimplex `θ : k ⟶ ⦋n+1⦌` misses vertex `n+1 ≠ i`,
    -- hence already lies inside the horn `Λ[n+1, i]`!
    have hLastOne : stdSimplex.asOrderHom α₀ (Fin.last (n + 1)) = 1 := by
      match hV : stdSimplex.asOrderHom α₀ (Fin.last (n + 1)) with
      | ⟨0, _⟩ => exact absurd hV hAllZero
      | ⟨1, _⟩ => rfl
    have hiNeLast : i ≠ Fin.last (n + 1) := fun hEq ↦ lt_irrefl _ (hEq ▸ hi)
    have hMemHorn : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋n + 1⦌),
        (∀ j, stdSimplex.asOrderHom α₀ (θ.toOrderHom j) = 0) →
        stdSimplex.objEquiv.symm θ ∈ (SSet.horn (n + 1) i).obj (op k) := by
      intro k θ hθ
      refine (SSet.mem_horn_iff_notMem_range _ _).2 ⟨Fin.last (n + 1), hiNeLast.symm, ?_⟩
      rintro ⟨j, hj⟩
      have h0 := hθ j
      change θ.toOrderHom j = Fin.last (n + 1) at hj
      rw [hj, hLastOne] at h0
      exact absurd h0 (by decide)
    have hSubZero : ∀ (k : SimplexCategory) (θ : k ⟶ ⦋n + 1⦌)
        (hθ : ∀ j, stdSimplex.asOrderHom α₀ (θ.toOrderHom j) = 0) (j : Fin (k.len + 1)),
        stdSimplex.asOrderHom
          (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).base j = 0 :=
      fun k θ hθ j ↦ by
        rw [hBaseEq (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩,
          Equiv.apply_symm_apply, asOrderHom_stdSimplex_map]
        exact hθ j
    obtain ⟨lY, hlY⟩ := SSet.KanComplex.hornFilling (n := n) (i := i) (h ≫ arrowFiberProjY p)
    let sTop : (arrowFiberModel p) _⦋n + 1⦌ :=
      { base := α₀
        y := SSet.yonedaEquiv lY
        x := fun k θ hθ ↦
          (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).x k (𝟙 k) (hSubZero k θ hθ)
        x_nat := fun {k k'} φ θ hθ ↦ by
          have hMap : (SSet.horn (n + 1) i).toSSet.map φ.op
              ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩ =
              ⟨stdSimplex.objEquiv.symm (φ ≫ θ), hMemHorn k' (φ ≫ θ) (fun j ↦ hθ (φ.toOrderHom j))⟩ := by
            apply Subtype.ext; apply stdSimplex.ext; intro r; rfl
          have hNat : h.app (op k') ⟨stdSimplex.objEquiv.symm (φ ≫ θ),
                hMemHorn k' (φ ≫ θ) (fun j ↦ hθ (φ.toOrderHom j))⟩ =
              (arrowFiberModel p).map φ.op
                (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩) := by
            rw [← hMap]; exact sset_naturality_app h φ.op _
          have h1 : ∀ (a b : ArrowFiberSimplex p (op k')) (hab : a = b) (ha hb),
              a.x k' (𝟙 k') ha = b.x k' (𝟙 k') hb := by
            rintro a _ rfl ha hb; rfl
          rw [h1 _ _ hNat _ (fun j ↦ hSubZero k θ hθ (φ.toOrderHom j))]
          have hNatX := (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).x_nat φ (𝟙 k)
            (hSubZero k θ hθ)
          have hStep : (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).x k' (𝟙 k' ≫ φ)
              (fun j ↦ hSubZero k θ hθ (φ.toOrderHom j)) =
              (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).x k' (φ ≫ 𝟙 k)
                (fun j ↦ hSubZero k θ hθ (φ.toOrderHom j)) := rfl
          exact hStep.trans hNatX
        comm := fun k θ hθ ↦ by
          have hc := (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).comm k (𝟙 k)
            (hSubZero k θ hθ)
          rw [op_id, sset_map_id_app] at hc
          have hYeq : (h.app (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).y =
              lY.app (op k) (stdSimplex.objEquiv.symm θ) :=
            (sset_comp_app hlY.symm (op k) ⟨stdSimplex.objEquiv.symm θ, hMemHorn k θ hθ⟩).symm
          exact hc.trans (hYeq.trans (stdSimplex_app_eq lY θ)) }
    refine ⟨⟨SSet.yonedaEquiv.symm sTop, ?_, ?_⟩⟩
    · ext m u
      let ψ : m.unop ⟶ ⦋n + 1⦌ := stdSimplex.objEquiv u.1
      have hlApp : ((SSet.horn (n + 1) i).ι ≫ SSet.yonedaEquiv.symm sTop).app m u =
          (arrowFiberModel p).map ψ.op sTop := by
        change (SSet.yonedaEquiv.symm sTop).app m u.1 = _
        have hEq := stdSimplex_app_eq (SSet.yonedaEquiv.symm sTop) ψ
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hEq
        exact hEq
      change ((SSet.horn (n + 1) i).ι ≫ SSet.yonedaEquiv.symm sTop).app m u = h.app m u
      rw [hlApp]
      apply ArrowFiberSimplex.ext
      · exact (hBaseEq m u).symm
      · change Y.map ψ.op (SSet.yonedaEquiv lY) = (h.app m u).y
        have hEq := stdSimplex_app_eq lY ψ
        rw [Equiv.symm_apply_apply] at hEq
        exact hEq.symm.trans (sset_comp_app hlY.symm m u)
      · intro k θ hs ht
        change (h.app (op k) ⟨stdSimplex.objEquiv.symm (θ ≫ ψ), _⟩).x k (𝟙 k) _ = (h.app m u).x k θ ht
        have hMap : (SSet.horn (n + 1) i).toSSet.map θ.op u =
            ⟨stdSimplex.objEquiv.symm (θ ≫ ψ), hMemHorn k (θ ≫ ψ) hs⟩ := by
          apply Subtype.ext; apply stdSimplex.ext; intro r; rfl
        have hNat : h.app (op k) ⟨stdSimplex.objEquiv.symm (θ ≫ ψ), hMemHorn k (θ ≫ ψ) hs⟩ =
            (arrowFiberModel p).map θ.op (h.app m u) := by
          rw [← hMap]; exact sset_naturality_app h θ.op u
        have h1 : ∀ (a b : ArrowFiberSimplex p (op k)) (hab : a = b) (ha hb),
            a.x k (𝟙 k) ha = b.x k (𝟙 k) hb := by
          rintro a _ rfl ha hb; rfl
        rw [h1 _ _ hNat _ (fun j ↦ ht j)]
        change (h.app m u).x k (𝟙 k ≫ θ) _ = (h.app m u).x k θ ht
        simp only [Category.id_comp]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl

/-- Any `X` equipped with the constant `0`-map `X ⟶ Δ[0] ⟶ Δ[1]` is its own `0`-fiber. -/
private theorem isPullback_zeroFiber_id (X : SSet.{u}) :
    IsPullback (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) where
  w := Category.id_comp _
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦ by
    refine ⟨s.fst, Category.comp_id _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
    intro l hl _
    exact (Category.comp_id l).symm.trans hl⟩

/-- The strict `0`-fiber of `arrowFiberProj p` is canonically isomorphic to `X`. -/
def arrowFiberZeroIso {X Y : SSet.{u}} (p : X ⟶ Y) :
    pullback (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) ≅ X :=
  let hPbId := isPullback_zeroFiber_id X
  let hBaseZero : ∀ (m : SimplexCategoryᵒᵖ)
      (t : (pullback (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).obj m)
      (j : Fin (m.unop.len + 1)),
      stdSimplex.asOrderHom ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).base j = 0 :=
    fun m t j ↦ by
      have hW : ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).base =
          (stdSimplex.δ (1 : Fin 2)).app m
            ((pullback.snd (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t) :=
        sset_comp_app (pullback.condition (f := arrowFiberProj p) (g := stdSimplex.δ (1 : Fin 2))) m t
      rw [hW]; exact δ_one_app_asOrderHom _ j
  { hom :=
      { app := fun m ↦ TypeCat.ofHom fun t ↦
          ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).x m.unop (𝟙 m.unop)
            (hBaseZero m t)
        naturality := fun {m m'} ψ ↦ by
          ext t
          have hNat := sset_naturality_app
            (pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))) ψ t
          have h1 : ∀ (a b : ArrowFiberSimplex p m') (hab : a = b) (ha hb),
              a.x m'.unop (𝟙 m'.unop) ha = b.x m'.unop (𝟙 m'.unop) hb := by
            rintro a _ rfl ha hb; rfl
          change ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m'
              ((pullback (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).map ψ t)).x
              m'.unop (𝟙 m'.unop) _ = _
          rw [h1 _ _ hNat _ (fun j ↦ hBaseZero m t (ψ.unop.toOrderHom j))]
          have hNatX := ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).x_nat
            ψ.unop (𝟙 m.unop) (hBaseZero m t)
          change ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).x
              m'.unop (𝟙 m'.unop ≫ ψ.unop) _ =
            X.map ψ (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m t).x
              m.unop (𝟙 m.unop) _)
          simpa only [Category.id_comp, Category.comp_id, Quiver.Hom.op_unop] using hNatX }
    inv := pullback.lift
      ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).1
      (stdSimplex.isTerminalObj₀.from X)
      ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).2
    hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst,
          Category.id_comp (pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)))]
        ext m t
        cases m with
        | op r =>
          apply ArrowFiberSimplex.ext
          · have hW : ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).base =
                (stdSimplex.δ (1 : Fin 2)).app (op r)
                  ((pullback.snd (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t) :=
              sset_comp_app (pullback.condition (f := arrowFiberProj p) (g := stdSimplex.δ (1 : Fin 2))) (op r) t
            change (stdSimplex.δ (1 : Fin 2)).app (op r) ((stdSimplex.isTerminalObj₀.from X).app (op r) _) =
              ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).base
            rw [hW]; congr 1; apply stdSimplex.ext; intro j
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          · change p.app (op r) (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x r (𝟙 r) _) =
              ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).y
            have hc := ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).comm
              r (𝟙 r) (hBaseZero (op r) t)
            rw [op_id, sset_map_id_app] at hc
            exact hc
          · intro k θ hs ht
            have hSub : ∀ (i : Fin (k.len + 1)),
                stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2)).app (op k)
                  (X.map θ.op (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x r (𝟙 r)
                    (hBaseZero (op r) t)))) i = 0 :=
              fun i ↦ δ_one_app_asOrderHom _ i
            change (exists_unique_zeroFiber_lift hPbId
                (X.map θ.op (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x r (𝟙 r) (hBaseZero (op r) t)))
                hSub).exists.choose =
              ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x k θ ht
            have hEq : (exists_unique_zeroFiber_lift hPbId
                (X.map θ.op (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x r (𝟙 r) (hBaseZero (op r) t)))
                hSub).exists.choose =
                X.map θ.op (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x r (𝟙 r) (hBaseZero (op r) t)) :=
              (exists_unique_zeroFiber_lift hPbId _ hSub).exists.choose_spec
            rw [hEq]
            have hNatX := ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r) t).x_nat
              θ (𝟙 r) (hBaseZero (op r) t)
            rw [← hNatX]; congr 1; exact Category.comp_id θ
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    inv_hom_id := by
      ext m x
      cases m with
      | op r =>
        have h1 : (pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r)
            ((pullback.lift
              ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).1
              (stdSimplex.isTerminalObj₀.from X)
              ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).2).app (op r) x) =
            ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).1.app (op r) x :=
          sset_comp_app (pullback.lift_fst _ _ _) (op r) x
        have h2 : ∀ (a b : ArrowFiberSimplex p (op r)) (hab : a = b) (ha hb),
            a.x r (𝟙 r) ha = b.x r (𝟙 r) hb := by
          rintro a _ rfl ha hb; rfl
        change ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app (op r)
          ((pullback.lift
            ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).1
            (stdSimplex.isTerminalObj₀.from X)
            ((arrowFiberHomEquiv p hPbId).symm ⟨(𝟙 X, p), rfl⟩).2).app (op r) x)).x r (𝟙 r) _ = x
        rw [h2 _ _ h1 _ (fun j ↦ δ_one_app_asOrderHom _ j)]
        have hIdX : X.map (𝟙 r).op x = x := by rw [op_id]; exact sset_map_id_app x
        have hSub : ∀ j, stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2)).app (op r)
            (X.map (𝟙 r).op x)) j = 0 := fun j ↦ by
          rw [sset_naturality_app (stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2))
            (𝟙 r).op x, op_id, sset_map_id_app]
          exact δ_one_app_asOrderHom _ j
        have hEq : (exists_unique_zeroFiber_lift hPbId (X.map (𝟙 r).op x) hSub).exists.choose =
            X.map (𝟙 r).op x :=
          (exists_unique_zeroFiber_lift hPbId _ hSub).exists.choose_spec
        change (exists_unique_zeroFiber_lift hPbId (X.map (𝟙 r).op x) hSub).exists.choose = x
        rw [hEq, hIdX] }

/-- The strict `1`-fiber of `arrowFiberProj p` is canonically isomorphic to `Y`. -/
def arrowFiberOneIso {X Y : SSet.{u}} (p : X ⟶ Y) :
    pullback (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2)) ≅ Y where
  hom := pullback.fst (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2)) ≫ arrowFiberProjY p
  inv := pullback.lift
    { app := fun m ↦ TypeCat.ofHom fun y ↦
        { base := (stdSimplex.δ (0 : Fin 2)).app m ((stdSimplex.isTerminalObj₀.from Y).app m y)
          y := y
          x := fun k θ h ↦ False.elim (by
            have h0 := h ⟨0, Nat.zero_lt_succ _⟩
            have h1 : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m
                ((stdSimplex.isTerminalObj₀.from Y).app m y)) (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) = 1 :=
              δ_zero_app_asOrderHom _ _
            rw [h1] at h0; exact absurd h0 (by decide))
          x_nat := fun φ θ h ↦ False.elim (by
            have h0 := h ⟨0, Nat.zero_lt_succ _⟩
            have h1 : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m
                ((stdSimplex.isTerminalObj₀.from Y).app m y)) (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) = 1 :=
              δ_zero_app_asOrderHom _ _
            rw [h1] at h0; exact absurd h0 (by decide))
          comm := fun k θ h ↦ False.elim (by
            have h0 := h ⟨0, Nat.zero_lt_succ _⟩
            have h1 : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m
                ((stdSimplex.isTerminalObj₀.from Y).app m y)) (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) = 1 :=
              δ_zero_app_asOrderHom _ _
            rw [h1] at h0; exact absurd h0 (by decide)) }
      naturality := fun {m m'} ψ ↦ by
        ext y
        apply ArrowFiberSimplex.ext
        · exact sset_naturality_app (stdSimplex.isTerminalObj₀.from Y ≫ stdSimplex.δ (0 : Fin 2)) ψ y
        · rfl
        · intro k θ hs _
          exfalso
          have h0 := hs ⟨0, Nat.zero_lt_succ _⟩
          have h1 := δ_zero_app_asOrderHom ((stdSimplex.isTerminalObj₀.from Y).app m' (Y.map ψ y))
            (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)
          change stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m'
              ((stdSimplex.isTerminalObj₀.from Y).app m' (Y.map ψ y)))
              (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) = 0 at h0
          rw [h1] at h0; exact absurd h0 (by decide) }
    (stdSimplex.isTerminalObj₀.from Y)
    (by ext m y; rfl)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext m t
      cases m with
      | op r =>
        apply ArrowFiberSimplex.ext
        · have hW : ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2))).app (op r) t).base =
              (stdSimplex.δ (0 : Fin 2)).app (op r)
                ((pullback.snd (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2))).app (op r) t) :=
            sset_comp_app (pullback.condition (f := arrowFiberProj p) (g := stdSimplex.δ (0 : Fin 2))) (op r) t
          change (stdSimplex.δ (0 : Fin 2)).app (op r) ((stdSimplex.isTerminalObj₀.from Y).app (op r) _) =
            ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2))).app (op r) t).base
          rw [hW]; congr 1; apply stdSimplex.ext; intro j
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        · rfl
        · intro k θ hs _
          exfalso
          have h0 := hs ⟨0, Nat.zero_lt_succ _⟩
          have h1 := δ_zero_app_asOrderHom ((stdSimplex.isTerminalObj₀.from Y).app (op r)
              (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2))).app (op r) t).y))
              (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)
          have h0' : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op r)
              ((stdSimplex.isTerminalObj₀.from Y).app (op r)
                (((pullback.fst (arrowFiberProj p) (stdSimplex.δ (0 : Fin 2))).app (op r) t).y)))
              (θ.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) = 0 := h0
          rw [h1] at h0'; exact absurd h0' (by decide)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [← Category.assoc, pullback.lift_fst]
    ext m y; rfl

private theorem isPullback_whiskerRight_zeroFiber {S₀ S : SSet.{u}}
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (T : SSet.{u}) :
    IsPullback (ι₀ ▷ T) (stdSimplex.isTerminalObj₀.from (S₀ ⊗ T))
      (fst S T ≫ π) (stdSimplex.δ (1 : Fin 2)) where
  w := by
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, hPb.w, ← Category.assoc]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦ by
    refine ⟨lift (hPb.lift (s.fst ≫ fst S T) s.snd (by rw [Category.assoc]; exact s.condition))
      (s.fst ≫ snd S T), ?_, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · change lift _ _ ≫ (ι₀ ▷ T) ≫ fst S T = s.fst ≫ fst S T
        rw [whiskerRight_fst, lift_fst_assoc, hPb.lift_fst]
      · change lift _ _ ≫ (ι₀ ▷ T) ≫ snd S T = s.fst ≫ snd S T
        rw [whiskerRight_snd, lift_snd]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro l hl _
      have hl' : l ≫ (ι₀ ▷ T) = s.fst := hl
      apply CartesianMonoidalCategory.hom_ext
      · apply hPb.hom_ext
        · rw [lift_fst, hPb.lift_fst, ← hl']
          calc (l ≫ fst S₀ T) ≫ ι₀ = l ≫ fst S₀ T ≫ ι₀ := Category.assoc _ _ _
            _ = l ≫ (ι₀ ▷ T) ≫ fst S T := congrArg (l ≫ ·) (whiskerRight_fst ι₀ T).symm
            _ = (l ≫ ι₀ ▷ T) ≫ fst S T := (Category.assoc _ _ _).symm
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [lift_snd, ← hl', Category.assoc, whiskerRight_snd]⟩

/-- Pointwise equivalence underlying `sectionSpaceArrowFiberIso`. -/
private def sectionSpaceArrowFiberEquiv {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) :
    (sectionSpace (arrowFiberProj p) π).obj m ≃
      (pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y)).obj m :=
  let T := (Δ[m.unop.len] : SSet.{u})
  let hPbT := isPullback_whiskerRight_zeroFiber hPb T
  (SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv (arrowFiberProj p) π T)).trans <|
  (arrowFiberHomEquiv p hPbT).trans <|
  { toFun := fun g ↦ SSet.yonedaEquiv <|
      pullback.lift (curry g.1.1) (curry g.1.2) (by
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry, g.2])
    invFun := fun v ↦
      ⟨(uncurry (SSet.yonedaEquiv.symm v ≫ pullback.fst _ _),
        uncurry (SSet.yonedaEquiv.symm v ≫ pullback.snd _ _)), by
          rw [← uncurry_natural_right, Category.assoc, pullback.condition,
            ← Category.assoc, uncurry_pre_app]⟩
    left_inv := fun g ↦ by
      apply Subtype.ext; apply Prod.ext
      · change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ pullback.fst _ _) = g.1.1
        rw [Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry]
      · change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ pullback.snd _ _) = g.1.2
        rw [Equiv.symm_apply_apply, pullback.lift_snd, uncurry_curry]
    right_inv := fun v ↦ by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, curry_uncurry]
      · rw [pullback.lift_snd, curry_uncurry] }

private theorem sectionSpaceArrowFiberEquiv_fst {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (v : (sectionSpace (arrowFiberProj p) π).obj m) :
    SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb m v) ≫
      pullback.fst ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y) =
    curry (arrowFiberHomEquiv p (isPullback_whiskerRight_zeroFiber hPb (Δ[m.unop.len] : SSet.{u}))
      (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v))).1.1 := by
  dsimp only [sectionSpaceArrowFiberEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, pullback.lift_fst]

private theorem sectionSpaceArrowFiberEquiv_snd {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (v : (sectionSpace (arrowFiberProj p) π).obj m) :
    SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb m v) ≫
      pullback.snd ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y) =
    curry ((sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val ≫
      arrowFiberProjY p) := by
  dsimp only [sectionSpaceArrowFiberEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, pullback.lift_snd]; rfl

/-- For any `π : S ⟶ Δ[1]` with strict `0`-fiber `S₀`, the section space of `arrowFiberProj p`
over `π` is canonically isomorphic to `X^{S₀} ×_{Y^{S₀}} Y^S`, naturally in `(S, π)`. -/
def sectionSpaceArrowFiberIso {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2))) :
    sectionSpace (arrowFiberProj p) π ≅
      pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y) :=
  NatIso.ofComponents (fun m ↦ (sectionSpaceArrowFiberEquiv p hPb m).toIso)
    (fun {m m'} ψ ↦ by
      apply ConcreteCategory.hom_ext; intro v
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · change SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb m'
            ((sectionSpace (arrowFiberProj p) π).map ψ v)) ≫ pullback.fst _ _ =
          SSet.yonedaEquiv.symm ((pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y)).map ψ
            (sectionSpaceArrowFiberEquiv p hPb m v)) ≫ pullback.fst _ _
        rw [sectionSpaceArrowFiberEquiv_fst,
          yonedaEquiv_symm_map_eq (Z := pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y)),
          Category.assoc, sectionSpaceArrowFiberEquiv_fst]
        apply uncurry_injective
        rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
        have hV := yonedaEquiv_symm_map_eq (Z := sectionSpace (arrowFiberProj p) π) ψ v
        have hSec : (sectionSpaceHomEquiv (arrowFiberProj p) π _
            (stdSimplex.map ψ.unop ≫ SSet.yonedaEquiv.symm v)).val =
            (S ◁ stdSimplex.map ψ.unop) ≫
              (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val :=
          sectionSpaceHomEquiv_comp_parameter (arrowFiberProj p) π (SSet.yonedaEquiv.symm v)
            (stdSimplex.map ψ.unop)
        have hE : sectionSpaceHomEquiv (arrowFiberProj p) π _
              (SSet.yonedaEquiv.symm ((sectionSpace (arrowFiberProj p) π).map ψ v)) =
            ⟨(S ◁ stdSimplex.map ψ.unop) ≫
              (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val, by
                rw [Category.assoc, (sectionSpaceHomEquiv (arrowFiberProj p) π _ _).property,
                  whiskerLeft_fst_assoc]⟩ :=
          Subtype.ext (by rw [hV, hSec])
        rw [hE]
        exact congrArg Prod.fst (arrowFiberHomEquiv_naturality p
          (hPb := isPullback_whiskerRight_zeroFiber hPb (Δ[m.unop.len] : SSet.{u}))
          (hPb' := isPullback_whiskerRight_zeroFiber hPb (Δ[m'.unop.len] : SSet.{u}))
          (S₀ ◁ stdSimplex.map ψ.unop) (S ◁ stdSimplex.map ψ.unop)
          (by rw [whiskerLeft_fst_assoc])
          (by rw [← whisker_exchange])
          (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)))
      · change SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb m'
            ((sectionSpace (arrowFiberProj p) π).map ψ v)) ≫ pullback.snd _ _ =
          SSet.yonedaEquiv.symm ((pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y)).map ψ
            (sectionSpaceArrowFiberEquiv p hPb m v)) ≫ pullback.snd _ _
        rw [sectionSpaceArrowFiberEquiv_snd,
          yonedaEquiv_symm_map_eq (Z := pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y)),
          Category.assoc, sectionSpaceArrowFiberEquiv_snd]
        apply uncurry_injective
        rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
        have hV := yonedaEquiv_symm_map_eq (Z := sectionSpace (arrowFiberProj p) π) ψ v
        have hSec : (sectionSpaceHomEquiv (arrowFiberProj p) π _
            (stdSimplex.map ψ.unop ≫ SSet.yonedaEquiv.symm v)).val =
            (S ◁ stdSimplex.map ψ.unop) ≫
              (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val :=
          sectionSpaceHomEquiv_comp_parameter (arrowFiberProj p) π (SSet.yonedaEquiv.symm v)
            (stdSimplex.map ψ.unop)
        rw [hV, hSec, Category.assoc])

/-- Naturality of `sectionSpaceArrowFiberIso` with respect to morphisms `(w₀, w) : (S₀', S') ⟶ (S₀, S)`
over `Δ[1]`. -/
theorem sectionSpaceArrowFiberIso_naturality {X Y S₀ S S₀' S' : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPb : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    {ι₀' : S₀' ⟶ S'} {π' : S' ⟶ (Δ[1] : SSet.{u})}
    (hPb' : IsPullback ι₀' (stdSimplex.isTerminalObj₀.from S₀') π' (stdSimplex.δ (1 : Fin 2)))
    (w₀ : S₀' ⟶ S₀) (w : S' ⟶ S) (hw : w ≫ π = π') (hw₀ : w₀ ≫ ι₀ = ι₀' ≫ w) :
    sectionSpaceRestrictTo (arrowFiberProj p) w hw ≫ (sectionSpaceArrowFiberIso p hPb').hom =
      (sectionSpaceArrowFiberIso p hPb).hom ≫
        pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre w₀).app X)
          (pullback.snd _ _ ≫ (MonoidalClosed.pre w).app Y) (by
            rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre w₀).naturality p,
              pullback.condition_assoc, pre_comp_app', pre_comp_app', hw₀]) := by
  let gLift : pullback ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y) ⟶
      pullback ((ihom S₀').map p) ((MonoidalClosed.pre ι₀').app Y) :=
    pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre w₀).app X)
      (pullback.snd _ _ ≫ (MonoidalClosed.pre w).app Y) (by
        rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre w₀).naturality p,
          pullback.condition_assoc, pre_comp_app', pre_comp_app', hw₀])
  change _ = (sectionSpaceArrowFiberIso p hPb).hom ≫ gLift
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro v
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · change SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb' m
        ((sectionSpaceRestrictTo (arrowFiberProj p) w hw).app m v)) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (gLift.app m (sectionSpaceArrowFiberEquiv p hPb m v)) ≫ pullback.fst _ _
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst,
      ← Category.assoc, sectionSpaceArrowFiberEquiv_fst, sectionSpaceArrowFiberEquiv_fst]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry]
    have hV : SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo (arrowFiberProj p) w hw).app m v) =
        SSet.yonedaEquiv.symm v ≫ sectionSpaceRestrictTo (arrowFiberProj p) w hw :=
      (SSet.yonedaEquiv_symm_comp v _).symm
    have hRes : (sectionSpaceHomEquiv (arrowFiberProj p) π' _
        (SSet.yonedaEquiv.symm v ≫ sectionSpaceRestrictTo (arrowFiberProj p) w hw)).val =
        (w ▷ _) ≫ (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val := by
      have := sectionSpaceHomEquiv_comp_restriction (arrowFiberProj p) π w (SSet.yonedaEquiv.symm v)
      subst hw; exact this
    have hEq : sectionSpaceHomEquiv (arrowFiberProj p) π' _
          (SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo (arrowFiberProj p) w hw).app m v)) =
        ⟨(w ▷ _) ≫ (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val, by
          rw [Category.assoc, (sectionSpaceHomEquiv (arrowFiberProj p) π _ _).property,
            whiskerRight_fst_assoc, hw]⟩ :=
      Subtype.ext (by rw [hV, hRes])
    rw [hEq]
    exact congrArg Prod.fst (arrowFiberHomEquiv_naturality p
      (hPb := isPullback_whiskerRight_zeroFiber hPb (Δ[m.unop.len] : SSet.{u}))
      (hPb' := isPullback_whiskerRight_zeroFiber hPb' (Δ[m.unop.len] : SSet.{u}))
      (w₀ ▷ _) (w ▷ _) (by rw [whiskerRight_fst_assoc, hw])
      (by rw [← comp_whiskerRight, hw₀, comp_whiskerRight])
      (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)))
  · change SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p hPb' m
        ((sectionSpaceRestrictTo (arrowFiberProj p) w hw).app m v)) ≫ pullback.snd _ _ =
      SSet.yonedaEquiv.symm (gLift.app m (sectionSpaceArrowFiberEquiv p hPb m v)) ≫ pullback.snd _ _
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd,
      ← Category.assoc, sectionSpaceArrowFiberEquiv_snd, sectionSpaceArrowFiberEquiv_snd]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry]
    have hV : SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo (arrowFiberProj p) w hw).app m v) =
        SSet.yonedaEquiv.symm v ≫ sectionSpaceRestrictTo (arrowFiberProj p) w hw :=
      (SSet.yonedaEquiv_symm_comp v _).symm
    have hRes : (sectionSpaceHomEquiv (arrowFiberProj p) π' _
        (SSet.yonedaEquiv.symm v ≫ sectionSpaceRestrictTo (arrowFiberProj p) w hw)).val =
        (w ▷ _) ≫ (sectionSpaceHomEquiv (arrowFiberProj p) π _ (SSet.yonedaEquiv.symm v)).val := by
      have := sectionSpaceHomEquiv_comp_restriction (arrowFiberProj p) π w (SSet.yonedaEquiv.symm v)
      subst hw; exact this
    rw [hV, hRes, Category.assoc]

/-- The `0`-fiber of `arrowShapeProj i : arrowShape i ⟶ Δ[1]` is `A` (via `arrowShapeZero i`),
for every morphism `i : A ⟶ B`. -/
theorem isPullback_arrowShapeZero {A B : SSet.{u}} (i : A ⟶ B) :
    IsPullback (arrowShapeZero i) (stdSimplex.isTerminalObj₀.from A)
      (arrowShapeProj i) (stdSimplex.δ (1 : Fin 2)) where
  w := by
    rw [arrowShapeZero, Category.assoc, arrowShapeInl_proj, SSet.ι₀_snd,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
  isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦ by
    have hEq0 : s.fst ≫ arrowShapeProj i = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      calc s.fst ≫ arrowShapeProj i
          = s.snd ≫ stdSimplex.δ (1 : Fin 2) := s.condition
        _ = s.snd ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
              congrArg (s.snd ≫ ·) stdSimplex.δ_one_eq_const
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := SSet.comp_const _ _
    have hLift : ∀ (m : SimplexCategoryᵒᵖ) (t : s.pt.obj m),
        ∃! a : A.obj m, (arrowShapeZero i).app m a = s.fst.app m t := by
      intro m t
      have hPO := (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i).map
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj m)
      have hNe01 : stdSimplex.const 1 (1 : Fin 2) m ≠ stdSimplex.const 1 (0 : Fin 2) m := fun h ↦ by
        have h0 : (1 : Fin 2) = 0 :=
          congrArg (fun z ↦ stdSimplex.asOrderHom z ⟨0, Nat.zero_lt_succ _⟩) h
        exact absurd h0 (by decide)
      let fL : ((A ⊗ (Δ[1] : SSet.{u})).obj m) ⟶ Option (A.obj m) :=
        TypeCat.ofHom fun p ↦ if p.2 = stdSimplex.const 1 0 m then some p.1 else none
      let fR : (B.obj m) ⟶ Option (A.obj m) :=
        TypeCat.ofHom fun _ ↦ none
      let χ : (arrowShape i).obj m ⟶ Option (A.obj m) :=
        hPO.desc fL fR (by
          apply ConcreteCategory.hom_ext; intro a
          change (if stdSimplex.const 1 1 m = stdSimplex.const 1 0 m then some a else none) = none
          exact ite_eq_right_iff.2 fun h ↦ absurd h hNe01)
      have hχ_inl : ∀ (a : A.obj m) (α : (Δ[1] : SSet.{u}).obj m),
          χ ((arrowShapeInl i).app m (a, α)) =
            if α = stdSimplex.const 1 0 m then some a else none := fun a α ↦ by
        let p : (A ⊗ (Δ[1] : SSet.{u})).obj m := (a, α)
        exact ConcreteCategory.congr_hom (hPO.inl_desc fL fR _) p
      have hProj_t : (arrowShapeProj i).app m (s.fst.app m t) = stdSimplex.const 1 0 m :=
        sset_comp_app hEq0 m t
      obtain ⟨j, u, hu⟩ := Types.jointly_surjective_of_isColimit hPO.isColimit (s.fst.app m t)
      cases j with
      | none =>
        have hP : (arrowShapeProj i).app m (s.fst.app m t) = stdSimplex.const 1 1 m := by
          have hu' : (SSet.ι₁ ≫ arrowShapeInl i).app m u = s.fst.app m t := hu
          rw [← hu']
          exact sset_comp_app (by rw [Category.assoc, arrowShapeInl_proj i, SSet.ι₁_snd (X := A)]) m u
        exact absurd (hP.symm.trans hProj_t) hNe01
      | some w =>
        cases w with
        | left =>
          rcases u with ⟨a, α⟩
          have hu' : (arrowShapeInl i).app m (a, α) = s.fst.app m t := hu
          have hα : α = stdSimplex.const 1 0 m := by
            have hP : (arrowShapeProj i).app m ((arrowShapeInl i).app m (a, α)) = α :=
              sset_comp_app (arrowShapeInl_proj i) m (a, α)
            rw [← hP, hu', hProj_t]
          subst hα
          refine ⟨a, hu', ?_⟩
          intro a' ha'
          have hEq := congrArg χ (ha'.trans hu'.symm)
          change χ ((arrowShapeInl i).app m (a', stdSimplex.const 1 0 m)) =
            χ ((arrowShapeInl i).app m (a, stdSimplex.const 1 0 m)) at hEq
          rw [hχ_inl, hχ_inl] at hEq
          simpa only [↓reduceIte, Option.some.injEq] using hEq
        | right =>
          have hu' : (arrowShapeInr i).app m u = s.fst.app m t := hu
          have hP : (arrowShapeProj i).app m (s.fst.app m t) = stdSimplex.const 1 1 m := by
            rw [← hu']
            exact sset_comp_app (arrowShapeInr_proj i) m u
          exact absurd (hP.symm.trans hProj_t) hNe01
    let liftMap : s.pt ⟶ A :=
      { app := fun m ↦ TypeCat.ofHom fun t ↦ (hLift m t).exists.choose
        naturality := fun {m m'} ψ ↦ by
          ext t
          apply (hLift m' (s.pt.map ψ t)).unique
          · exact (hLift m' (s.pt.map ψ t)).exists.choose_spec
          · change (arrowShapeZero i).app m' (A.map ψ (hLift m t).exists.choose) =
              s.fst.app m' (s.pt.map ψ t)
            rw [sset_naturality_app (arrowShapeZero i) ψ, (hLift m t).exists.choose_spec,
              ← sset_naturality_app s.fst ψ t] }
    refine ⟨liftMap, ?_, ?_, ?_⟩
    · ext m t; exact (hLift m t).exists.choose_spec
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro l hl _
      ext m t
      apply (hLift m t).unique
      · exact sset_comp_app hl m t
      · exact (hLift m t).exists.choose_spec⟩

end ArrowFiberModel

/-! ### Section 2: Covariant equivalence `Φ : pullback proj e ⟶ arrowFiberModel (ulift p)` -/

section SpacesFiberComparison

abbrev spacesPointed : SSet.{u + 1} :=
  fixedSourceArrows (spaces.ofKan onePointSpace.{u})

abbrev spacesProj : spacesPointed.{u} ⟶ spaces.{u} :=
  fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{u})

private theorem leftFibrations_spacesProj : leftFibrations spacesProj.{u} :=
  leftFibrations_fixedSourceArrowsTarget _

/-- The max map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, `(s, t) ↦ max(s, t)`. -/
private def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) where
  app m := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦ max (stdSimplex.asOrderHom p.1 j)
      (stdSimplex.asOrderHom p.2 j), fun a b hab ↦
        max_le_max ((stdSimplex.asOrderHom p.1).monotone hab)
          ((stdSimplex.asOrderHom p.2).monotone hab)⟩)
  naturality _ _ _ := by ext ⟨p₁, p₂⟩; apply stdSimplex.ext; intro j; rfl

private theorem ι₀_intervalMax :
    (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ intervalMax = 𝟙 (Δ[1] : SSet.{u}) := by
  ext m s; apply stdSimplex.ext; intro j
  change max (stdSimplex.asOrderHom s j) 0 = stdSimplex.asOrderHom s j
  exact max_eq_left (Fin.zero_le _)

private theorem ι₁_intervalMax :
    (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ intervalMax =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m s; apply stdSimplex.ext; intro j
  change max (stdSimplex.asOrderHom s j) 1 = 1
  exact max_eq_right (Fin.le_last _)

private theorem δ_one_whiskerRight_intervalMax :
    (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ intervalMax =
      snd (Δ[0] : SSet.{u}) Δ[1] := by
  ext m ⟨a, b⟩
  cases m with
  | op k =>
    apply stdSimplex.ext; intro j
    change max (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app (op k) a) j)
      (stdSimplex.asOrderHom b j) = stdSimplex.asOrderHom b j
    rw [δ_one_app_asOrderHom]
    exact max_eq_right (Fin.zero_le _)

private theorem δ_zero_whiskerRight_intervalMax :
    (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ intervalMax =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m ⟨a, b⟩
  cases m with
  | op k =>
    apply stdSimplex.ext; intro j
    change max (stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op k) a) j)
      (stdSimplex.asOrderHom b j) = 1
    rw [δ_zero_app_asOrderHom]
    exact max_eq_left (Fin.le_last _)

/-- Homotopy extension property for a monomorphism `ι : A ⟶ B` and a Kan complex `Z`:
given `g : B ⟶ Z` and a homotopy `H : SSet.Homotopy (ι ≫ g) h`, there exists `g' : B ⟶ Z`
homotopic to `g` with `ι ≫ g' = h`. -/
private theorem exists_homotopy_extension {A B Z : SSet.{u}} [Z.KanComplex]
    (ι : A ⟶ B) [Mono ι] (g : B ⟶ Z) {h : A ⟶ Z} (H : SSet.Homotopy (ι ≫ g) h) :
    ∃ g' : B ⟶ Z, Nonempty (SSet.Homotopy g g') ∧ ι ≫ g' = h := by
  have hLF : IsLeftFibration (stdSimplex.isTerminalObj₀.from Z) := by
    intro n i _
    constructor
    intro f _ _
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (n := n) (i := i) f
    exact ⟨⟨l, hl.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  let E := (initialEndpoint : SSet.{u})
  have hWhisker (W : SSet.{u}) :
      W ◁ initialEndpoint.ι = fst W E ≫ (SSet.ι₀ : W ⟶ W ⊗ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd]
      ext m z
      cases m with
      | op k =>
        apply stdSimplex.ext; intro j
        have hMem : stdSimplex.asOrderHom z.2.1 j ∈ ({0} : Finset (Fin 2)) :=
          z.2.2 (Finset.mem_image.2 ⟨j, by rw [Finset.top_eq_univ]; exact Finset.mem_univ j, rfl⟩)
        exact Finset.mem_singleton.1 hMem
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (curriedTensor SSet.{u}) ι initialEndpoint.ι
  let a := fst B E ≫ g
  let b := H.h
  have hab : (ι ▷ E) ≫ a = (A ◁ initialEndpoint.ι) ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, whiskerRight_fst, hWhisker A, Category.assoc, Category.assoc, H.h₀]
  let fTop := P.isPushout.desc a b hab
  let sq : CommSq fTop P.ι (stdSimplex.isTerminalObj₀.from Z) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : HasLiftingProperty P.ι (stdSimplex.isTerminalObj₀.from Z) :=
    (isLeftFibration_iff_initialEndpoint_pushoutProduct _).1 hLF ι
  let : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  let G : B ⊗ (Δ[1] : SSet.{u}) ⟶ Z := sq.lift
  have hG_inl : (B ◁ initialEndpoint.ι) ≫ G = fst B E ≫ g := by
    change ((curriedTensor SSet.{u}).obj B).map initialEndpoint.ι ≫ G = a
    rw [← P.inl_ι, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
  have hG_inr : (ι ▷ (Δ[1] : SSet.{u})) ≫ G = H.h := by
    change ((curriedTensor SSet.{u}).map ι).app (Δ[1] : SSet.{u}) ≫ G = b
    rw [← P.inr_ι, Category.assoc, sq.fac_left, P.isPushout.inr_desc]
  have hG₀ : SSet.ι₀ ≫ G = g := by
    let pt₀ : (Δ[0] : SSet.{u}) ⟶ E :=
      { app := fun m ↦ TypeCat.ofHom fun _ ↦ ⟨stdSimplex.const 1 0 m, by
          cases m with
          | op k =>
            intro j hj
            simp only [Finset.mem_image, Finset.top_eq_univ, Finset.mem_univ, true_and] at hj
            rcases hj with ⟨r, rfl⟩
            exact Finset.mem_singleton.2 rfl⟩
        naturality := fun _ _ _ ↦ by ext _; apply Subtype.ext; apply stdSimplex.ext; intro j; rfl }
    have h1 : lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ pt₀) ≫ (B ◁ initialEndpoint.ι) = SSet.ι₀ := by
      rw [hWhisker B, ← Category.assoc, lift_fst, Category.id_comp]
    rw [← h1, Category.assoc, hG_inl, ← Category.assoc, lift_fst, Category.id_comp]
  refine ⟨SSet.ι₁ ≫ G, ⟨simplicialHomotopyOfCylinder G hG₀ rfl⟩, ?_⟩
  rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hG_inr, H.h₁]

/-- The strict `0`-fiber of `pullback spacesProj e ⟶ Δ[1]` is canonically isomorphic to
`cylinderMappingFiber * X`. -/
def spacesEdgeZeroFiberIso {X Y : KanCat.{u}} (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    pullback (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
      (stdSimplex.δ (1 : Fin 2)) ≅
      cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X) where
  hom := pullback.lift
      (pullback.fst _ _ ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const, SSet.comp_const]) ≫
    (fixedSourceTargetFiberIso (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X)).hom
  inv := pullback.lift
    (pullback.lift
      (cylinderToFixedSource (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X))
      (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2))
      (by
        rw [cylinderToFixedSource_target, Category.assoc, e.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]))
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [pullback.lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_fst, cylinderToFixedSource, Category.assoc, Iso.hom_inv_id_assoc,
          pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_snd]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
            pullback.condition.symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (fixedSourceTargetFiberIso (spaces.ofKan onePointSpace.{u})
      (spaces.ofKan X)).inv).1
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply pullback.hom_ext
    · simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict `1`-fiber of `pullback spacesProj e ⟶ Δ[1]` is canonically isomorphic to
`cylinderMappingFiber * Y`. -/
def spacesEdgeOneFiberIso {X Y : KanCat.{u}} (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    pullback (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
      (stdSimplex.δ (0 : Fin 2)) ≅
      cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y) where
  hom := pullback.lift
      (pullback.fst _ _ ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const, SSet.comp_const]) ≫
    (fixedSourceTargetFiberIso (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y)).hom
  inv := pullback.lift
    (pullback.lift
      (cylinderToFixedSource (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y))
      (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2))
      (by
        rw [cylinderToFixedSource_target, Category.assoc, e.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]))
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [pullback.lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_fst, cylinderToFixedSource, Category.assoc, Iso.hom_inv_id_assoc,
          pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_snd]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
            pullback.condition.symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (fixedSourceTargetFiberIso (spaces.ofKan onePointSpace.{u})
      (spaces.ofKan Y)).inv).1
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply pullback.hom_ext
    · simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[reassoc]
theorem spacesEdgeZeroFiberIso_inv_fst {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    (spacesEdgeZeroFiberIso e).inv ≫
      pullback.fst (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
        (stdSimplex.δ (1 : Fin 2)) ≫
      pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) =
      cylinderToFixedSource (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X) := by
  dsimp only [spacesEdgeZeroFiberIso]
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

@[reassoc]
theorem spacesEdgeOneFiberIso_inv_fst {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    (spacesEdgeOneFiberIso e).inv ≫
      pullback.fst (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
        (stdSimplex.δ (0 : Fin 2)) ≫
      pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) =
      cylinderToFixedSource (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y) := by
  dsimp only [spacesEdgeOneFiberIso]
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

/-- A covariant equivalence between the pullback of `spacesProj` along an edge `e` of `spaces.{u}`
and the strict left-fibration model `arrowFiberModel (ulift (spacesHom e).hom)`, normalized on
the `0`-fiber. -/
structure ArrowFiberEquivalence {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) where
  hom : Over.mk (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)) ⟶
    Over.mk (arrowFiberProj ((SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom))
  isSecEquiv : RightFibrationSectionEquivalence hom
  zero_homotopy : Nonempty (SSet.Homotopy
    (liftedSpaceToCylinder X ≫ (spacesEdgeZeroFiberIso e).inv ≫
      vertexFiberMap _ _ hom.left hom.w (stdSimplex.δ (1 : Fin 2)) ≫
      (arrowFiberZeroIso ((SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom)).hom)
    (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj X.obj)))

/-- Helper: conjugating a map between Kan complexes with a simplicial homotopy inverse by
isomorphisms preserves `HasSimplicialHomotopyInverse`. -/
private theorem hasSimplicialHomotopyInverse_of_iso_conj {A B C D : SSet.{u}}
    (e₁ : A ≅ B) (e₂ : C ≅ D) {f : A ⟶ C} {g : B ⟶ D}
    (h : e₁.inv ≫ f ≫ e₂.hom = g) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse f := by
  obtain ⟨r, ⟨hL⟩, ⟨hR⟩⟩ := hg
  have hf : f = e₁.hom ≫ g ≫ e₂.inv := by
    rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨e₂.hom ≫ r ≫ e₁.inv, ?_, ?_⟩
  · refine ⟨simplicialHomotopyOfCylinder ((e₁.hom ▷ Δ[1]) ≫ hL.h ≫ e₁.inv) ?_ ?_⟩
    · rw [SSet.ι₀_comp_assoc, hL.h₀_assoc, hf]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [SSet.ι₁_comp_assoc, hL.h₁_assoc, Category.id_comp, Iso.hom_inv_id]
  · refine ⟨simplicialHomotopyOfCylinder ((e₂.hom ▷ Δ[1]) ≫ hR.h ≫ e₂.inv) ?_ ?_⟩
    · rw [SSet.ι₀_comp_assoc, hR.h₀_assoc, hf]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [SSet.ι₁_comp_assoc, hR.h₁_assoc, Category.id_comp, Iso.hom_inv_id]

set_option maxHeartbeats 600000 in
/-- Construct a covariant equivalence `Φ : pullback spacesProj e ⟶ arrowFiberModel (ulift p)`
over `Δ[1]` for any edge `e : Edge (spaces.ofKan X) (spaces.ofKan Y)`. -/
theorem exists_arrowFiber_sectionEquivalence {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    Nonempty (ArrowFiberEquivalence e) := by
  let P_e := pullback spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let π_e : P_e ⟶ (Δ[1] : SSet.{u + 1}) := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let p' : lifted X ⟶ lifted Y := (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  let : (lifted X).KanComplex := inferInstance
  let : (lifted Y).KanComplex := inferInstance
  let : (cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : (cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have hπ_e : leftFibrations π_e :=
    leftFibrations.of_isPullback
      (IsPullback.of_hasPullback spacesProj.{u} (SSet.yonedaEquiv.symm e.edge))
      leftFibrations_spacesProj
  let P₀ := pullback π_e (stdSimplex.δ (1 : Fin 2))
  let ι₀ : P₀ ⟶ P_e := pullback.fst π_e (stdSimplex.δ (1 : Fin 2))
  let P₁ := pullback π_e (stdSimplex.δ (0 : Fin 2))
  let ι₁ : P₁ ⟶ P_e := pullback.fst π_e (stdSimplex.δ (0 : Fin 2))
  have : Mono ι₀ := ⟨fun f g h ↦ by
    apply pullback.hom_ext
    · exact h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let eP₀ := spacesEdgeZeroFiberIso e
  let eP₁ := spacesEdgeOneFiberIso e
  -- Lift `𝟙 P_e : P_e ⊗ {0} ⟶ P_e` along the left fibration `π_e` over `(π_e ▷ Δ[1]) ≫ intervalMax`.
  let sqK : CommSq (𝟙 P_e) SSet.ι₀ π_e ((π_e ▷ (Δ[1] : SSet.{u + 1})) ≫ intervalMax) :=
    ⟨by rw [Category.id_comp, SSet.ι₀_comp_assoc, ι₀_intervalMax, Category.comp_id]⟩
  have hLiftK : sqK.HasLift := (leftAnodyneExtensions_initialCylinderEndpoint P_e _ hπ_e).sq_hasLift sqK
  let K : P_e ⊗ (Δ[1] : SSet.{u + 1}) ⟶ P_e := sqK.lift
  have hK₀ : SSet.ι₀ ≫ K = 𝟙 P_e := sqK.fac_left
  have hK_proj : K ≫ π_e = (π_e ▷ (Δ[1] : SSet.{u + 1})) ≫ intervalMax := sqK.fac_right
  -- At `t = 1`, `SSet.ι₁ ≫ K` lies over `1 ∈ Δ[1]`, hence factors through `P₁`.
  have hK₁_proj : (SSet.ι₁ ≫ K) ≫ π_e =
      stdSimplex.isTerminalObj₀.from P_e ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [Category.assoc, hK_proj, SSet.ι₁_comp_assoc, ι₁_intervalMax, SSet.comp_const,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let k₁ : P_e ⟶ P₁ := pullback.lift (SSet.ι₁ ≫ K) (stdSimplex.isTerminalObj₀.from P_e) hK₁_proj
  have hk₁_ι₁ : k₁ ≫ ι₁ = SSet.ι₁ ≫ K := pullback.lift_fst _ _ _
  -- Homotopy inverses to `liftedSpaceToCylinder X` and `liftedSpaceToCylinder Y`.
  obtain ⟨r_X, ⟨hRX_L⟩, ⟨hRX_R⟩⟩ := liftedSpaceToCylinder_inverse X
  obtain ⟨r_Y, ⟨hRY_L⟩, ⟨hRY_R⟩⟩ := liftedSpaceToCylinder_inverse Y
  let g₀ : P₀ ⟶ lifted X := eP₀.hom ≫ r_X
  let g₁' : P_e ⟶ lifted Y := k₁ ≫ eP₁.hom ≫ r_Y
  -- By `family_transport`, `ι₀ ≫ g₁'` is simplicially homotopic to `g₀ ≫ p'`.
  have hHom₀ : Nonempty (SSet.Homotopy (ι₀ ≫ g₁') (g₀ ≫ p')) := by
    let L₀ : P₀ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spacesPointed.{u} :=
      (ι₀ ▷ (Δ[1] : SSet.{u + 1})) ≫ K ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
    have hL₀_proj : L₀ ≫ spacesProj.{u} = snd P₀ Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
      dsimp only [L₀]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc K, hK_proj,
        ← Category.assoc (ι₀ ▷ _), ← Category.assoc (ι₀ ▷ _), ← comp_whiskerRight,
        pullback.condition, comp_whiskerRight_assoc, δ_one_whiskerRight_intervalMax,
        whiskerRight_snd]
    have hL₀_0 : SSet.ι₀ ≫ L₀ = eP₀.hom ≫ cylinderToFixedSource _ _ := by
      dsimp only [L₀]
      rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀ K, hK₀, Category.id_comp,
        ← spacesEdgeZeroFiberIso_inv_fst e, Iso.hom_inv_id_assoc]
    have hL₀_1 : SSet.ι₁ ≫ L₀ = (ι₀ ≫ k₁ ≫ eP₁.hom) ≫ cylinderToFixedSource _ _ := by
      dsimp only [L₀]
      calc SSet.ι₁ ≫ (ι₀ ▷ (Δ[1] : SSet.{u + 1})) ≫ K ≫
              pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
          = ι₀ ≫ (SSet.ι₁ ≫ K) ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) := by
              rw [SSet.ι₁_comp_assoc, Category.assoc]
        _ = ι₀ ≫ k₁ ≫ (ι₁ ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)) := by
              rw [← hk₁_ι₁, Category.assoc]
        _ = ι₀ ≫ k₁ ≫ (eP₁.hom ≫ eP₁.inv) ≫
              (ι₁ ≫ pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)) := by
              rw [Iso.hom_inv_id, Category.id_comp]
        _ = (ι₀ ≫ k₁ ≫ eP₁.hom) ≫ cylinderToFixedSource _ _ := by
              simp only [Category.assoc]
              exact congrArg (ι₀ ≫ k₁ ≫ eP₁.hom ≫ ·) (spacesEdgeOneFiberIso_inv_fst e)
    have hTrans := family_transport e g₀ hL₀_proj (by
      rw [hL₀_0, family, incl_homotopic_iff]
      have hInv := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
        (KanHomotopyCategory.homotopy_precomp eP₀.hom hRX_R)
      rw [Category.comp_id] at hInv
      exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 hInv.symm)
    have hEnd : SectionHomotopic spacesProj.{u} (at' Y) (family (ι₀ ≫ g₁')) (SSet.ι₁ ≫ L₀) := by
      rw [hL₀_1, family, incl_homotopic_iff]
      have hInv := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
        (KanHomotopyCategory.homotopy_precomp (ι₀ ≫ k₁ ≫ eP₁.hom) hRY_R)
      rw [Category.comp_id] at hInv
      exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
        (by simpa only [g₁', Category.assoc] using hInv)
    exact (family_homotopic_iff (ι₀ ≫ g₁') (g₀ ≫ p')).1
      (hEnd.trans leftFibrations_spacesProj hTrans)
  -- Deform `g₁'` along `ι₀` to get `g₁ : P_e ⟶ lifted Y` with `ι₀ ≫ g₁ = g₀ ≫ p'` on the nose!
  obtain ⟨H₀⟩ := hHom₀
  obtain ⟨g₁, ⟨hHg₁⟩, hg₁_eq⟩ := exists_homotopy_extension ι₀ g₁' H₀
  -- Assemble `Φ : Over.mk π_e ⟶ Over.mk (arrowFiberProj p')` via `arrowFiberHomEquiv`.
  let hPB₀ : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from P₀) π_e (stdSimplex.δ (1 : Fin 2)) := by
    have hTerm : pullback.snd π_e (stdSimplex.δ (1 : Fin 2)) = stdSimplex.isTerminalObj₀.from P₀ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact hTerm ▸ IsPullback.of_hasPullback π_e (stdSimplex.δ (1 : Fin 2))
  let Φ_pair := (arrowFiberHomEquiv p' hPB₀).symm ⟨(g₀, g₁), hg₁_eq.symm⟩
  let Φ : Over.mk π_e ⟶ Over.mk (arrowFiberProj p') := Over.homMk Φ_pair.1 Φ_pair.2
  have hΦ_eval : arrowFiberHomEquiv p' hPB₀ Φ_pair = ⟨(g₀, g₁), hg₁_eq.symm⟩ :=
    Equiv.apply_symm_apply _ _
  -- Check the `0`-fiber map `Φ_0 ≫ (arrowFiberZeroIso p').hom = g₀`.
  have hΦ₀_eq : vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (1 : Fin 2)) ≫
      (arrowFiberZeroIso p').hom = g₀ := by
    have h1 := congrArg (fun z ↦ z.1.1) hΦ_eval
    ext m t
    have ht := ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) t
    have hFst : (pullback.fst (arrowFiberProj p') (stdSimplex.δ (1 : Fin 2))).app m
        ((vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (1 : Fin 2))).app m t) =
        Φ_pair.1.app m (ι₀.app m t) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst (ι₀ ≫ Φ_pair.1) (pullback.snd π_e (stdSimplex.δ (1 : Fin 2))) _) m) t
    have hEqX : ∀ (a b : ArrowFiberSimplex p' m) (hab : a = b) (ha hb),
        a.x m.unop (𝟙 m.unop) ha = b.x m.unop (𝟙 m.unop) hb := by
      rintro a _ rfl ha hb; rfl
    change ((pullback.fst (arrowFiberProj p') (stdSimplex.δ (1 : Fin 2))).app m
        ((vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (1 : Fin 2))).app m t)).x
        m.unop (𝟙 m.unop) _ = g₀.app m t
    rw [hEqX _ _ hFst _ (by
      intro j
      have hW := sset_comp_app hPB₀.w m t
      have hP := sset_comp_app Φ_pair.2 m (ι₀.app m t)
      change (Φ_pair.1.app m (ι₀.app m t)).base = π_e.app m (ι₀.app m t) at hP
      rw [hP, hW]; exact δ_one_app_asOrderHom _ j)]
    exact ht
  -- Check the `1`-fiber map `Φ_1 ≫ (arrowFiberOneIso p').hom = ι₁ ≫ g₁`.
  have hΦ₁_eq : vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (0 : Fin 2)) ≫
      (arrowFiberOneIso p').hom = ι₁ ≫ g₁ := by
    have h2 : Φ.left ≫ arrowFiberProjY p' = g₁ := congrArg (fun z ↦ z.1.2) hΦ_eval
    dsimp only [arrowFiberOneIso, vertexFiberMap]
    rw [pullback.lift_fst_assoc, Category.assoc, h2]
  -- Show `ι₁ ≫ k₁ : P₁ ⟶ P₁` is simplicially homotopic to `𝟙 P₁`.
  have hk₁_homotopy : Nonempty (SSet.Homotopy (𝟙 P₁) (ι₁ ≫ k₁)) := by
    let L₁ : P₁ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ P_e := (ι₁ ▷ (Δ[1] : SSet.{u + 1})) ≫ K
    have hL₁_proj : L₁ ≫ π_e = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      dsimp only [L₁]
      rw [Category.assoc, hK_proj, ← Category.assoc, ← comp_whiskerRight, pullback.condition,
        comp_whiskerRight_assoc, δ_zero_whiskerRight_intervalMax, SSet.comp_const,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
    let H₁ : P₁ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ P₁ :=
      pullback.lift L₁ (stdSimplex.isTerminalObj₀.from _) hL₁_proj
    refine ⟨simplicialHomotopyOfCylinder H₁ ?_ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        dsimp only [L₁]
        rw [SSet.ι₀_comp_assoc, hK₀, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, hk₁_ι₁]
        dsimp only [L₁]
        rw [SSet.ι₁_comp_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Check `HasSimplicialHomotopyInverse` on both vertex fibers of `Δ[1]`.
  have hSecEquiv : RightFibrationSectionEquivalence Φ := by
    refine sectionEquivalence_of_leftFibrationVertexFibres Φ hπ_e
      (leftFibrations_arrowFiberProj p') fun v ↦ ?_
    have hv_cases : v = stdSimplex.δ (1 : Fin 2) ∨ v = stdSimplex.δ (0 : Fin 2) := by
      match hJ : stdSimplex.obj₀Equiv (SSet.yonedaEquiv v) with
      | ⟨0, _⟩ =>
        left
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro r
        have hr : r = 0 := Fin.eq_zero r
        subst hr
        have h0 := congrArg (fun z ↦ stdSimplex.asOrderHom z 0)
          (Equiv.symm_apply_apply stdSimplex.obj₀Equiv (SSet.yonedaEquiv v))
        rw [hJ] at h0
        exact h0.symm
      | ⟨1, _⟩ =>
        right
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro r
        have hr : r = 0 := Fin.eq_zero r
        subst hr
        have h0 := congrArg (fun z ↦ stdSimplex.asOrderHom z 0)
          (Equiv.symm_apply_apply stdSimplex.obj₀Equiv (SSet.yonedaEquiv v))
        rw [hJ] at h0
        exact h0.symm
    rcases hv_cases with rfl | rfl
    · refine hasSimplicialHomotopyInverse_of_iso_conj eP₀ (arrowFiberZeroIso p') ?_
        ⟨liftedSpaceToCylinder X, ⟨hRX_R⟩, ⟨hRX_L⟩⟩
      change eP₀.inv ≫ vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (1 : Fin 2)) ≫
          (arrowFiberZeroIso p').hom = r_X
      rw [hΦ₀_eq, Iso.inv_hom_id_assoc]
    · have hEquivY : HasSimplicialHomotopyInverse
          (eP₁.inv ≫ vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (0 : Fin 2)) ≫
            (arrowFiberOneIso p').hom) := by
        have hHom1 : Nonempty (SSet.Homotopy r_Y (eP₁.inv ≫ ι₁ ≫ g₁)) := by
          obtain ⟨Hk₁⟩ := hk₁_homotopy
          have hStep1 : Nonempty (SSet.Homotopy r_Y (eP₁.inv ≫ ι₁ ≫ g₁')) := by
            have hPost : Nonempty (SSet.Homotopy (𝟙 P₁ ≫ eP₁.hom ≫ r_Y) ((ι₁ ≫ k₁) ≫ eP₁.hom ≫ r_Y)) :=
              KanHomotopyCategory.homotopy_postcomp Hk₁ (eP₁.hom ≫ r_Y)
            obtain ⟨hPre⟩ := KanHomotopyCategory.homotopy_precomp eP₁.inv hPost.some
            have hL : eP₁.inv ≫ 𝟙 P₁ ≫ eP₁.hom ≫ r_Y = r_Y := by
              rw [Category.id_comp, Iso.inv_hom_id_assoc]
            have hR : eP₁.inv ≫ (ι₁ ≫ k₁) ≫ eP₁.hom ≫ r_Y = eP₁.inv ≫ ι₁ ≫ g₁' := by
              simp only [g₁', Category.assoc]
            rw [hL, hR] at hPre
            exact ⟨hPre⟩
          have hStep2 : Nonempty (SSet.Homotopy (eP₁.inv ≫ ι₁ ≫ g₁') (eP₁.inv ≫ ι₁ ≫ g₁)) :=
            KanHomotopyCategory.homotopy_precomp (eP₁.inv ≫ ι₁) hHg₁
          exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
            (((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hStep1).trans
              ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hStep2))
        rw [hΦ₁_eq]
        refine (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_
        rw [← (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hHom1]
        exact (isIso_toKanHomotopyCategory_map_iff_of_kan r_Y).2
          ⟨liftedSpaceToCylinder Y, ⟨hRY_R⟩, ⟨hRY_L⟩⟩
      exact hasSimplicialHomotopyInverse_of_iso_conj eP₁ (arrowFiberOneIso p') rfl hEquivY
  refine ⟨⟨Φ, hSecEquiv, ?_⟩⟩
  change Nonempty (SSet.Homotopy (liftedSpaceToCylinder X ≫ eP₀.inv ≫
      vertexFiberMap π_e (arrowFiberProj p') Φ.left Φ.w (stdSimplex.δ (1 : Fin 2)) ≫
      (arrowFiberZeroIso p').hom) (𝟙 (lifted X)))
  rw [hΦ₀_eq, Iso.inv_hom_id_assoc]
  exact ⟨hRX_L⟩

end SpacesFiberComparison

/-! ### Section 3: Strict Kan pullback comparison for `arrowShape i` -/

section StrictArrowShapeModel

local instance spacesArrowShapeKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The strict Kan pullback model `X^A ×_{Y^A} Y^B` for an arrow shape `i : A ⟶ B`. -/
abbrev strictArrowShapeModel {X Y A B : SSet.{u}} (p : X ⟶ Y) (i : A ⟶ B) : SSet.{u} :=
  pullback ((ihom A).map p) ((MonoidalClosed.pre i).app Y)

/-- Functoriality of `strictArrowShapeModel p` along a square `f ≫ i = i' ≫ g`. -/
def strictArrowShapeMap {X Y A' B' A B : SSet.{u}} (p : X ⟶ Y)
    {i' : A' ⟶ B'} {i : A ⟶ B} (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g) :
    strictArrowShapeModel p i ⟶ strictArrowShapeModel p i' :=
  pullback.lift
    (pullback.fst ((ihom A).map p) ((MonoidalClosed.pre i).app Y) ≫ (MonoidalClosed.pre f).app X)
    (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre i).app Y) ≫ (MonoidalClosed.pre g).app Y)
    (by
      rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre f).naturality p,
        pullback.condition_assoc, pre_comp_app', pre_comp_app', w])

@[reassoc (attr := simp)]
theorem strictArrowShapeMap_fst {X Y A' B' A B : SSet.{u}} (p : X ⟶ Y)
    {i' : A' ⟶ B'} {i : A ⟶ B} (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g) :
    strictArrowShapeMap p f g w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (MonoidalClosed.pre f).app X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem strictArrowShapeMap_snd {X Y A' B' A B : SSet.{u}} (p : X ⟶ Y)
    {i' : A' ⟶ B'} {i : A ⟶ B} (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g) :
    strictArrowShapeMap p f g w ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (MonoidalClosed.pre g).app Y :=
  pullback.lift_snd _ _ _

/-- The comparison map `X^A ×_{Y^A} Y^B ⟶ X^A ×_{Y^A} Y^{arrowShape i}` induced by
`arrowShapeRetract i : arrowShape i ⟶ B`. -/
def strictArrowShapeRetractComparison {X Y A B : SSet.{u}} (p : X ⟶ Y) (i : A ⟶ B) :
    strictArrowShapeModel p i ⟶
      pullback ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y) :=
  pullback.lift
    (pullback.fst ((ihom A).map p) ((MonoidalClosed.pre i).app Y))
    (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre i).app Y) ≫
      (MonoidalClosed.pre (arrowShapeRetract i)).app Y)
    (by
      rw [Category.assoc, pre_comp_app', arrowShapeZero_retract, pullback.condition])

@[reassoc (attr := simp)]
theorem strictArrowShapeRetractComparison_fst {X Y A B : SSet.{u}} (p : X ⟶ Y) (i : A ⟶ B) :
    strictArrowShapeRetractComparison p i ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem strictArrowShapeRetractComparison_snd {X Y A B : SSet.{u}} (p : X ⟶ Y) (i : A ⟶ B) :
    strictArrowShapeRetractComparison p i ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (MonoidalClosed.pre (arrowShapeRetract i)).app Y :=
  pullback.lift_snd _ _ _

/-- Naturality of `strictArrowShapeRetractComparison` along any `arrowShapeMap f g w`. -/
theorem strictArrowShapeRetractComparison_naturality {X Y A' B' A B : SSet.{u}} (p : X ⟶ Y)
    {i' : A' ⟶ B'} {i : A ⟶ B} (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g) :
    strictArrowShapeRetractComparison p i ≫
      pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre f).app X)
        (pullback.snd _ _ ≫ (MonoidalClosed.pre (arrowShapeMap f g w)).app Y) (by
          rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre f).naturality p,
            pullback.condition_assoc, pre_comp_app' f (arrowShapeZero i),
            pre_comp_app' (arrowShapeZero i') (arrowShapeMap f g w), arrowShapeZero_map]) =
    strictArrowShapeMap p f g w ≫ strictArrowShapeRetractComparison p i' := by
  have hRet : arrowShapeMap f g w ≫ arrowShapeRetract i = arrowShapeRetract i' ≫ g := by
    apply pushout.hom_ext
    · rw [arrowShapeInl_map_assoc]
      dsimp only [arrowShapeRetract]
      rw [pushout.inl_desc, pushout.inl_desc_assoc, whiskerRight_fst_assoc, Category.assoc, w]
    · rw [arrowShapeInr_map_assoc, arrowShapeInr_retract, ← Category.assoc, arrowShapeInr_retract,
        Category.id_comp, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, strictArrowShapeRetractComparison_fst,
      strictArrowShapeRetractComparison_fst_assoc, strictArrowShapeMap_fst]
  · simp only [Category.assoc, pullback.lift_snd, strictArrowShapeRetractComparison_snd,
      strictArrowShapeRetractComparison_snd_assoc, strictArrowShapeMap_snd_assoc]
    rw [pre_comp_app', pre_comp_app', hRet]

/-- For a Kan fibration `p : X ⟶ Y` between Kan complexes, `strictArrowShapeRetractComparison p i`
is a weak equivalence in `kanQuillenModelCategory` (for EVERY `i : A ⟶ B`, even non-monomorphisms). -/
theorem weakEquivalence_strictArrowShapeRetractComparison {X Y A B : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p] (i : A ⟶ B) :
    WeakEquivalence (strictArrowShapeRetractComparison p i) := by
  have hAnod : SSet.anodyneExtensions (arrowShapeInr i) :=
    SSet.anodyneExtensions.of_isPushout (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i).flip
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_terminalCylinderEndpoint A))
  have hInrRLP : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre (arrowShapeInr i)).app Y) :=
    SSet.anodyneExtensions.rlp_pre hAnod
  have hInrWeq : WeakEquivalence ((MonoidalClosed.pre (arrowShapeInr i)).app Y) :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms
        ((MonoidalClosed.pre (arrowShapeInr i)).app Y) hInrRLP))
  have hRetComp : (MonoidalClosed.pre (arrowShapeRetract i)).app Y ≫
      (MonoidalClosed.pre (arrowShapeInr i)).app Y = 𝟙 ((ihom B).obj Y) := by
    rw [pre_comp_app', arrowShapeInr_retract, MonoidalClosed.pre_id, NatTrans.id_app]
  have hRetWeq : WeakEquivalence ((MonoidalClosed.pre (arrowShapeRetract i)).app Y) := by
    have hCompMem : weakEquivalences SSet.{u}
        ((MonoidalClosed.pre (arrowShapeRetract i)).app Y ≫
          (MonoidalClosed.pre (arrowShapeInr i)).app Y) := by
      rw [hRetComp]; exact (weakEquivalences SSet.{u}).id_mem _
    exact (weakEquivalence_iff _).2
      ((weakEquivalences SSet.{u}).of_postcomp _ _ ((weakEquivalence_iff _).1 hInrWeq) hCompMem)
  have hFibP : Fibration ((ihom A).map p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro U V j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨k⟩⟩ := hj
    have : HasLiftingProperty (A ◁ (SSet.horn.{u} (n + 1) k).ι) p :=
      ((SSet.anodyneExtensions.horn_ι k).whiskerLeft A) p
        ((fibration_iff p).1 inferInstance)
    exact ((ihom.adjunction A).hasLiftingProperty_iff (SSet.horn.{u} (n + 1) k).ι p).1 this
  have hFibR : Fibration (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y)) := by
    rw [fibration_iff]
    exact (fibrations SSet.{u}).of_isPullback
      (IsPullback.of_hasPullback ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y))
      (mem_fibrations _)
  have hPB : IsPullback (strictArrowShapeRetractComparison p i)
      (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre i).app Y))
      (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y))
      ((MonoidalClosed.pre (arrowShapeRetract i)).app Y) := by
    have hRight := IsPullback.of_hasPullback ((ihom A).map p)
      ((MonoidalClosed.pre (arrowShapeZero i)).app Y)
    have hOuter : IsPullback
        (strictArrowShapeRetractComparison p i ≫
          pullback.fst ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y))
        (pullback.snd ((ihom A).map p) ((MonoidalClosed.pre i).app Y))
        ((ihom A).map p)
        ((MonoidalClosed.pre (arrowShapeRetract i)).app Y ≫
          (MonoidalClosed.pre (arrowShapeZero i)).app Y) := by
      simpa only [strictArrowShapeRetractComparison_fst, pre_comp_app', arrowShapeZero_retract] using
        IsPullback.of_hasPullback ((ihom A).map p) ((MonoidalClosed.pre i).app Y)
    exact IsPullback.of_right hOuter (strictArrowShapeRetractComparison_snd p i) hRight
  exact (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper hPB.flip hFibR hRetWeq

/-- Pointwise equivalence underlying `sectionSpacePullbackIso`. -/
private def sectionSpacePullbackEquiv {E B S K : SSet.{u}} (p : E ⟶ B) (e : S ⟶ B) (π : K ⟶ S)
    (m : SimplexCategoryᵒᵖ) :
    (sectionSpace (pullback.snd p e) π).obj m ≃ (sectionSpace p (π ≫ e)).obj m :=
  let T := (Δ[m.unop.len] : SSet.{u})
  let eMid : { φ : K ⊗ T ⟶ pullback p e // φ ≫ pullback.snd p e = fst K T ≫ π } ≃
      { ψ : K ⊗ T ⟶ E // ψ ≫ p = fst K T ≫ π ≫ e } :=
    { toFun := fun φ ↦ ⟨φ.val ≫ pullback.fst p e, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, φ.property, Category.assoc]⟩
      invFun := fun ψ ↦ ⟨pullback.lift ψ.val (fst K T ≫ π) (by rw [ψ.property, Category.assoc]),
        pullback.lift_snd _ _ _⟩
      left_inv := fun φ ↦ Subtype.ext <| by
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
        · rw [pullback.lift_snd, φ.property]
      right_inv := fun ψ ↦ Subtype.ext <| pullback.lift_fst _ _ _ }
  (SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv (pullback.snd p e) π T)).trans <|
  eMid.trans <| (sectionSpaceHomEquiv p (π ≫ e) T).symm.trans SSet.yonedaEquiv

private theorem sectionSpacePullbackEquiv_val {E B S K : SSet.{u}} (p : E ⟶ B) (e : S ⟶ B)
    (π : K ⟶ S) (m : SimplexCategoryᵒᵖ) (v : (sectionSpace (pullback.snd p e) π).obj m) :
    (sectionSpaceHomEquiv p (π ≫ e) (Δ[m.unop.len] : SSet.{u})
      (SSet.yonedaEquiv.symm (sectionSpacePullbackEquiv p e π m v))).val =
    (sectionSpaceHomEquiv (pullback.snd p e) π (Δ[m.unop.len] : SSet.{u})
      (SSet.yonedaEquiv.symm v)).val ≫ pullback.fst p e := by
  dsimp only [sectionSpacePullbackEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Pullback of a left fibration `p : E ⟶ B` along `e : S ⟶ B` has section spaces isomorphic to
sections of `p` over `π ≫ e`, naturally in `π : K ⟶ S`. -/
def sectionSpacePullbackIso {E B S K : SSet.{u}} (p : E ⟶ B) (e : S ⟶ B) (π : K ⟶ S) :
    sectionSpace (pullback.snd p e) π ≅ sectionSpace p (π ≫ e) :=
  NatIso.ofComponents (fun m ↦ (sectionSpacePullbackEquiv p e π m).toIso)
    (fun {m m'} ψ ↦ by
      apply ConcreteCategory.hom_ext; intro v
      apply SSet.yonedaEquiv.symm.injective
      apply (sectionSpaceHomEquiv p (π ≫ e) (Δ[m'.unop.len] : SSet.{u})).injective
      apply Subtype.ext
      change (sectionSpaceHomEquiv p (π ≫ e) _
          (SSet.yonedaEquiv.symm (sectionSpacePullbackEquiv p e π m'
            ((sectionSpace (pullback.snd p e) π).map ψ v)))).val =
        (sectionSpaceHomEquiv p (π ≫ e) _
          (SSet.yonedaEquiv.symm ((sectionSpace p (π ≫ e)).map ψ
            (sectionSpacePullbackEquiv p e π m v)))).val
      rw [sectionSpacePullbackEquiv_val,
        yonedaEquiv_symm_map_eq (Z := sectionSpace (pullback.snd p e) π),
        yonedaEquiv_symm_map_eq (Z := sectionSpace p (π ≫ e)),
        sectionSpaceHomEquiv_comp_parameter (pullback.snd p e) π _ _,
        sectionSpaceHomEquiv_comp_parameter p (π ≫ e) _ _,
        sectionSpacePullbackEquiv_val, Category.assoc])

/-- Evaluation of `(sectionSpacePullbackIso p e π).hom` on a simplex `v` postcomposes with
`pullback.fst p e`. -/
theorem sectionSpacePullbackIso_hom_val {E B S K : SSet.{u}} (p : E ⟶ B) (e : S ⟶ B)
    (π : K ⟶ S) (m : SimplexCategoryᵒᵖ) (v : (sectionSpace (pullback.snd p e) π).obj m) :
    (sectionSpaceHomEquiv p (π ≫ e) (Δ[m.unop.len] : SSet.{u})
      (SSet.yonedaEquiv.symm v ≫ (sectionSpacePullbackIso p e π).hom)).val =
    (sectionSpaceHomEquiv (pullback.snd p e) π (Δ[m.unop.len] : SSet.{u})
      (SSet.yonedaEquiv.symm v)).val ≫ pullback.fst p e := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact sectionSpacePullbackEquiv_val p e π m v

private theorem sectionSpaceHomEquiv_comp_restrictTo {E S K' K : SSet.{u}}
    (p : E ⟶ S) {π : K ⟶ S} {π' : K' ⟶ S} (w : K' ⟶ K) (hw : w ≫ π = π')
    {T : SSet.{u}} (φ : T ⟶ sectionSpace p π) :
    (sectionSpaceHomEquiv p π' T (φ ≫ sectionSpaceRestrictTo p w hw)).val =
      (w ▷ T) ≫ (sectionSpaceHomEquiv p π T φ).val := by
  subst hw; exact sectionSpaceHomEquiv_comp_restriction p π w φ

/-- Naturality of `sectionSpacePullbackIso` with respect to restriction along `w : K' ⟶ K`. -/
theorem sectionSpacePullbackIso_restriction {E B S K' K : SSet.{u}}
    (p : E ⟶ B) (e : S ⟶ B) (π : K ⟶ S) (w : K' ⟶ K) :
    sectionSpaceRestriction w (pullback.snd p e) π ≫
      (sectionSpacePullbackIso p e (w ≫ π)).hom =
    (sectionSpacePullbackIso p e π).hom ≫
      sectionSpaceRestrictTo p w (Category.assoc w π e).symm := by
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro v
  change ((sectionSpacePullbackIso p e (w ≫ π)).hom.app m)
      ((sectionSpaceRestriction w (pullback.snd p e) π).app m v) =
    (sectionSpaceRestrictTo p w (Category.assoc w π e).symm).app m
      ((sectionSpacePullbackIso p e π).hom.app m v)
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv p ((w ≫ π) ≫ e) (Δ[m.unop.len] : SSet.{u})).injective
  apply Subtype.ext
  have h1 : SSet.yonedaEquiv.symm ((sectionSpaceRestriction w (pullback.snd p e) π).app m v) =
      SSet.yonedaEquiv.symm v ≫ sectionSpaceRestriction w (pullback.snd p e) π :=
    (SSet.yonedaEquiv_symm_comp v _).symm
  have h2 : SSet.yonedaEquiv.symm
      ((sectionSpaceRestrictTo p w (Category.assoc w π e).symm).app m
        ((sectionSpacePullbackIso p e π).hom.app m v)) =
      SSet.yonedaEquiv.symm ((sectionSpacePullbackIso p e π).hom.app m v) ≫
        sectionSpaceRestrictTo p w (Category.assoc w π e).symm :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [h2, sectionSpaceHomEquiv_comp_restrictTo]
  change (sectionSpaceHomEquiv p ((w ≫ π) ≫ e) _
      (SSet.yonedaEquiv.symm (sectionSpacePullbackEquiv p e (w ≫ π) m
        ((sectionSpaceRestriction w (pullback.snd p e) π).app m v)))).val =
    (w ▷ _) ≫ (sectionSpaceHomEquiv p (π ≫ e) _
      (SSet.yonedaEquiv.symm (sectionSpacePullbackEquiv p e π m v))).val
  rw [sectionSpacePullbackEquiv_val, sectionSpacePullbackEquiv_val, h1,
    sectionSpaceHomEquiv_comp_restriction (pullback.snd p e) π w _, Category.assoc]

/-- Naturality of `sectionSpacePostcompose` with respect to restriction along `w : K' ⟶ K`. -/
theorem sectionSpacePostcompose_restriction {E E' S K' K : SSet.{u}}
    (p : E ⟶ S) (q : E' ⟶ S) (f : E ⟶ E') (hf : f ≫ q = p) (w : K' ⟶ K) (π : K ⟶ S) :
    sectionSpaceRestriction w p π ≫ sectionSpacePostcompose p q f hf (w ≫ π) =
      sectionSpacePostcompose p q f hf π ≫ sectionSpaceRestriction w q π := by
  apply pullback.hom_ext
  · simp only [sectionSpacePostcompose, sectionSpaceRestriction, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    rw [(MonoidalClosed.pre w).naturality f]
  · simp only [sectionSpacePostcompose, sectionSpaceRestriction, Category.assoc,
      pullback.lift_snd]

private theorem isPullback_point_zeroFiber :
    IsPullback (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
      (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
  have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) =
      stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  exact hId ▸ isPullback_zeroFiber_id (Δ[0] : SSet.{u})

private theorem comp_pointCotensorNatIso_hom {T Z : SSet.{u}}
    (f : T ⟶ (ihom (Δ[0] : SSet.{u})).obj Z) :
    f ≫ pointCotensorNatIso.hom.app Z =
      lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ uncurry f := by
  have hLift : f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 ((ihom (Δ[0] : SSet.{u})).obj Z)) =
      lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ ((Δ[0] : SSet.{u}) ◁ f) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [pointCotensorNatIso_hom_app, ← Category.assoc, hLift, Category.assoc, ← uncurry_eq]

set_option maxHeartbeats 400000 in
/-- On the point `Δ[0] ⟶ Δ[1]` at `0`, `sectionSpaceArrowFiberIso` followed by `pointCotensorNatIso`
agrees with `pointSectionSpaceIso ≫ arrowFiberZeroIso`. -/
private theorem sectionSpaceArrowFiberIso_point_eval {X Y : SSet.{u}} (p : X ⟶ Y) :
    (sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom ≫
      pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) ((MonoidalClosed.pre (𝟙 (Δ[0] : SSet.{u}))).app Y) ≫
      pointCotensorNatIso.hom.app X =
    (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso p).hom := by
  ext m u
  let T : SSet.{u} := Δ[m.unop.len]
  let idM : T.obj m := SSet.yonedaEquiv (𝟙 T)
  let t : T ⟶ sectionSpace (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) := SSet.yonedaEquiv.symm u
  have ht_id : t.app m idM = u := by
    dsimp only [t, idM]
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hEvalL : ((sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom ≫
      pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) ((MonoidalClosed.pre (𝟙 (Δ[0] : SSet.{u}))).app Y) ≫
      pointCotensorNatIso.hom.app X).app m u =
      (t ≫ (sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom ≫
        pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) ((MonoidalClosed.pre (𝟙 (Δ[0] : SSet.{u}))).app Y) ≫
        pointCotensorNatIso.hom.app X).app m idM := by
    simp only [NatTrans.comp_app, types_comp_apply, ht_id]
  have hEvalR : ((pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso p).hom).app m u =
      (t ≫ (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
        (arrowFiberZeroIso p).hom).app m idM := by
    simp only [NatTrans.comp_app, types_comp_apply, ht_id]
  change ((sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom ≫
      pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) ((MonoidalClosed.pre (𝟙 (Δ[0] : SSet.{u}))).app Y) ≫
      pointCotensorNatIso.hom.app X).app m u =
    ((pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso p).hom).app m u
  rw [hEvalL, hEvalR]
  have hLHS : t ≫ (sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom ≫
      pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) ((MonoidalClosed.pre (𝟙 (Δ[0] : SSet.{u}))).app Y) ≫
      pointCotensorNatIso.hom.app X =
      lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (arrowFiberHomEquiv p (isPullback_whiskerRight_zeroFiber isPullback_point_zeroFiber T)
          ⟨(sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).val,
            (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).property⟩).1.1 := by
    rw [← Category.assoc, ← Category.assoc, comp_pointCotensorNatIso_hom]
    congr 1
    have hS : t ≫ (sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom =
        SSet.yonedaEquiv.symm (sectionSpaceArrowFiberEquiv p isPullback_point_zeroFiber m u) :=
      SSet.yonedaEquiv_symm_comp u (sectionSpaceArrowFiberIso p isPullback_point_zeroFiber).hom
    rw [hS, sectionSpaceArrowFiberEquiv_fst, uncurry_curry]
  have hRHS_fst : t ≫ (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
      pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) =
      lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).val := by
    rw [pointSectionSpaceIso_hom_fst, ← Category.assoc, comp_pointCotensorNatIso_hom]
    rfl
  rw [hLHS]
  have hFstApp : (pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m
      ((t ≫ (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom).app m idM) =
      (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).val).app m idM := by
    simpa only [NatTrans.comp_app, types_comp_apply] using
      ConcreteCategory.congr_hom (NatTrans.congr_app hRHS_fst m) idM
  have hEqX : ∀ (a b : ArrowFiberSimplex p m) (hab : a = b) (ha hb),
      a.x m.unop (𝟙 m.unop) ha = b.x m.unop (𝟙 m.unop) hb := by
    rintro a _ rfl ha hb; rfl
  change _ = ((pullback.fst (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).app m
      (((t ≫ (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom).app m idM))).x
      m.unop (𝟙 m.unop) _
  rw [hEqX _ _ hFstApp _ (by
    intro j
    have hComp : (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).val) ≫
        arrowFiberProj p = stdSimplex.isTerminalObj₀.from T ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [Category.assoc, (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).property,
        ← Category.assoc, lift_fst]
    have hProp := sset_comp_app hComp m idM
    change ((lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2)) T t).val).app m idM).base = _ at hProp
    rw [hProp]
    exact δ_one_app_asOrderHom _ j)]
  rfl

/-- Evaluation of `sectionSpaceArrowFiberIso p hPB` at a vertex `a₀ : Δ[0] ⟶ S₀` agrees with
restricting the section space to `a₀ ≫ ι₀ : Δ[0] ⟶ S` and projecting to the `0`-fiber `X`. -/
theorem sectionSpaceArrowFiberIso_eval {X Y S₀ S : SSet.{u}} (p : X ⟶ Y)
    {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u})}
    (hPB : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (a₀ : (Δ[0] : SSet.{u}) ⟶ S₀) :
    (sectionSpaceArrowFiberIso p hPB).hom ≫
      pullback.fst ((ihom S₀).map p) ((MonoidalClosed.pre ι₀).app Y) ≫ (MonoidalClosed.pre a₀).app X ≫
      pointCotensorNatIso.hom.app X =
    sectionSpaceRestrictTo (arrowFiberProj p) (a₀ ≫ ι₀) (by
        rw [Category.assoc, hPB.w, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (a₀ ≫ stdSimplex.isTerminalObj₀.from S₀) (𝟙 _),
          Category.id_comp]) ≫
      (pointSectionSpaceIso (arrowFiberProj p) (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso p).hom := by
  have hw : (a₀ ≫ ι₀) ≫ π = stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc, hPB.w, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (a₀ ≫ stdSimplex.isTerminalObj₀.from S₀) (𝟙 _),
      Category.id_comp]
  have hNat := sectionSpaceArrowFiberIso_naturality p hPB isPullback_point_zeroFiber a₀ (a₀ ≫ ι₀) hw
    (Category.id_comp _).symm
  have hEval := sectionSpaceArrowFiberIso_point_eval p
  rw [← hEval, ← Category.assoc (sectionSpaceRestrictTo _ _ _), hNat, Category.assoc,
    pullback.lift_fst_assoc, Category.assoc]

end StrictArrowShapeModel

end

end

end HigherToposTheory.RelativeHomotopySequence
