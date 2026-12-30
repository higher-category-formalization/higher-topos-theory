module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-!
# Classes of pointed spheres in simplicial homotopy groups

Let `X` be a Kan complex and `x` a vertex of `X`. A map `g : ∂Δ[n + 1] ⟶ X` which sends the last
vertex to `x` has a class in the simplicial homotopy group `πₙ(X, x)`, by
`SimplicialHomotopyGroup.equivPointedSpheres`.

- `SimplicialHomotopyGroup.sphereClass`: this class. Every element is such a class
  (`SimplicialHomotopyGroup.exists_sphereClass_eq`).
- `SimplicialHomotopyGroup.map_sphereClass`: pointed maps `f : X ⟶ Y` send the class of `g` to the
  class of `g ≫ f`.
- `SimplicialHomotopyGroup.sphereClass_const`: the constant sphere is the neutral element.
- `SimplicialHomotopyGroup.sphereClassLift`: a function of pointed spheres which is invariant under
  pointed homotopies is a function on the homotopy group.
- `SimplicialHomotopyGroup.map_injective_of_trivialKanFibrations`: a trivial Kan fibration is
  injective on homotopy groups of positive degree.
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite
open LeanFormalizations.Quasicategories (boundaryLastVertex)

namespace HigherToposTheory

noncomputable section

namespace SimplicialHomotopyGroup

variable {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- A map of the sphere which sends the last vertex to `x`, as a vertex of the space of pointed
spheres. -/
private def sphereVertex (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) : (pointedSpheres X n x : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ X g, mem_fiber (by
    rw [evalAtVertex_app_functionSpaceVertexEquiv, hg])⟩

private theorem pointedSphereMap_sphereVertex (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    pointedSphereMap (sphereVertex g hg) = g :=
  Equiv.symm_apply_apply _ _

private theorem pointedSphereMap_app (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) :
    (pointedSphereMap v).app (op ⦋0⦌) (boundaryLastVertex n) = x := by
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, pointedSphereMap, Equiv.apply_symm_apply]
  exact app_vertex_of_mem_fiber v

private theorem sphereVertex_pointedSphereMap (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) :
    sphereVertex (pointedSphereMap v) (pointedSphereMap_app v) = v :=
  Subtype.ext (Equiv.apply_symm_apply _ _)

/-- The class in `πₙ(X, x)` of a map `∂Δ[n + 1] ⟶ X` which sends the last vertex to `x`. -/
def sphereClass [X.KanComplex] (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) : SimplicialHomotopyGroup X n x :=
  (equivPointedSpheres X n x).symm (π₀.mk (sphereVertex g hg))

/-- Every element of a homotopy group is the class of a pointed sphere. -/
theorem exists_sphereClass_eq [X.KanComplex] (a : SimplicialHomotopyGroup X n x) :
    ∃ (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x),
      sphereClass g hg = a := by
  obtain ⟨v, hv⟩ := (equivPointedSpheres X n x a).mk_surjective
  refine ⟨pointedSphereMap v, pointedSphereMap_app v, ?_⟩
  rw [sphereClass, sphereVertex_pointedSphereMap, hv, Equiv.symm_apply_apply]

/-- The class of the sphere with last face `p` and constant other faces is the class of `p`. -/
theorem sphereClass_eq_mk [X.KanComplex] {p : X.PtSimplex n x} {g : (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) (h : boundary.ι (Fin.last (n + 1)) ≫ g = p.map)
    (h' : ∀ j : Fin (n + 1), boundary.ι j.castSucc ≫ g = SSet.const x) :
    sphereClass g hg = mk p := by
  rw [sphereClass, Equiv.symm_apply_eq]
  exact (equivPointedSpheres_mk (v := sphereVertex g hg)
    (by rw [pointedSphereMap_sphereVertex, h])
    (fun j ↦ by rw [pointedSphereMap_sphereVertex, h'])).symm

/-- The class of the constant sphere is the neutral element. -/
theorem sphereClass_const [X.KanComplex] :
    sphereClass (x := x) (SSet.const x : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (by simp) = 1 :=
  sphereClass_eq_mk _ (by rw [SSet.comp_const]; rfl) fun _ ↦ SSet.comp_const _ _

/-- The map of spaces of pointed spheres induced by a pointed map. -/
private def pointedSpheresMap (f : X ⟶ Y) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = y) :
    (pointedSpheres X n x : SSet.{u}) ⟶ (pointedSpheres Y n y : SSet.{u}) :=
  Subcomplex.lift ((pointedSpheres X n x).ι ≫ (ihom _).map f) (range_le_fiber _ (by
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, fiber_ι_comp, SSet.const_comp,
      h]))

private theorem pointedSpheresMap_app (f : X ⟶ Y) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = y)
    (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) :
    pointedSphereMap ((pointedSpheresMap f y h).app (op ⦋0⦌) v) = pointedSphereMap v ≫ f := by
  have h₁ := symm_curry_app (uncurry ((ihom (∂Δ[n + 1] : SSet.{u})).map f)) v.1
  have h₂ := symm_curry_app (uncurry (𝟙 ((ihom (∂Δ[n + 1] : SSet.{u})).obj X))) v.1
  rw [curry_uncurry] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ (congrArg (· ≫ f) h₂.symm))
  rw [Category.assoc, ← uncurry_natural_right, Category.id_comp]

/-- Pointed maps act on classes of spheres by composition. -/
theorem map_sphereClass [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (y : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = y) (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    map f y h (sphereClass g hg) = sphereClass (g ≫ f) (by
      change f.app (op ⦋0⦌) (g.app (op ⦋0⦌) _) = y
      rw [hg, h]) := by
  obtain ⟨p, hp⟩ := mk_surjective (sphereClass g hg)
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  have h₁ : π₀.mk v = π₀.mk (sphereVertex g hg) := by
    rw [← equivPointedSpheres_mk hv hv', hp, sphereClass, Equiv.apply_symm_apply]
  have h₂ := congrArg (mapπ₀ (pointedSpheresMap f y h)) h₁
  change π₀.mk ((pointedSpheresMap f y h).app (op ⦋0⦌) v) =
    π₀.mk ((pointedSpheresMap f y h).app (op ⦋0⦌) (sphereVertex g hg)) at h₂
  rw [← hp, map_mk, ← Equiv.apply_eq_iff_eq (equivPointedSpheres Y n y), sphereClass,
    Equiv.apply_symm_apply, equivPointedSpheres_mk (v := (pointedSpheresMap f y h).app (op ⦋0⦌) v),
    h₂]
  · rw [← sphereVertex_pointedSphereMap
      ((pointedSpheresMap f y h).app (op ⦋0⦌) (sphereVertex g hg))]
    congr 1
  · rw [pointedSpheresMap_app, ← Category.assoc, hv]
    rfl
  · intro j
    rw [pointedSpheresMap_app, ← Category.assoc, hv', SSet.const_comp, h]

/-- A function of pointed spheres which is invariant under pointed homotopies is defined on the
homotopy group. -/
def sphereClassLift [X.KanComplex] {β : Type*}
    (F : ∀ g : (∂Δ[n + 1] : SSet.{u}) ⟶ X, g.app (op ⦋0⦌) (boundaryLastVertex n) = x → β)
    (hF : ∀ (g g' : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (hg hg') (H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      ι₀ ≫ H = g → ι₁ ≫ H = g' →
        lift (SSet.const (boundaryLastVertex n)) (𝟙 Δ[1]) ≫ H = SSet.const x → F g hg = F g' hg') :
    SimplicialHomotopyGroup X n x → β :=
  (π₀.lift (fun v ↦ F (pointedSphereMap v) (pointedSphereMap_app v)) (fun v v' e ↦ by
    let φ := SSet.yonedaEquiv.symm e.edge ≫ (pointedSpheres X n x).ι
    have hφ (i : Fin 2) {w : (pointedSpheres X n x : SSet.{u}) _⦋0⦌}
        (hw : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w) :
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry φ =
          pointedSphereMap w := by
      rw [← symm_curry_app, curry_uncurry]
      have h' := congrArg SSet.yonedaEquiv hw
      rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      exact congrArg (fun z : (pointedSpheres X n x : SSet.{u}) _⦋0⦌ ↦
        (functionSpaceVertexEquiv _ X).symm z.1) h'
    refine hF _ _ _ _ (uncurry φ) (hφ 0 ?_) (hφ 1 ?_) ?_
    · rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm]
    · rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm]
    · rw [← comp_evalAtVertex, Category.assoc, fiber_ι_comp, SSet.comp_const])) ∘
      equivPointedSpheres X n x

theorem sphereClassLift_sphereClass [X.KanComplex] {β : Type*}
    (F : ∀ g : (∂Δ[n + 1] : SSet.{u}) ⟶ X, g.app (op ⦋0⦌) (boundaryLastVertex n) = x → β) (hF)
    (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    sphereClassLift F hF (sphereClass g hg) = F g hg := by
  rw [sphereClassLift, Function.comp_apply, sphereClass, Equiv.apply_symm_apply]
  change F (pointedSphereMap _) _ = _
  congr 1

/-- A trivial Kan fibration is injective on homotopy groups of positive degree. -/
theorem map_injective_of_trivialKanFibrations [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = y) :
    Function.Injective (map (n := n + 1) f y h) := by
  refine (injective_iff_map_eq_one (mapMonoidHom (n := n) f y h)).2 fun a ha ↦ ?_
  induction a using induction_on with | h p =>
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  obtain ⟨r⟩ := (nonempty_relStruct_last_iff _ _).2 ((mk_eq_mk_iff _ _).1 (ha.symm :
    mk .const = mk (p.pushforward' f y h)))
  have := (trivialKanFibrations_iff _).1 hf (n + 2)
  have sq : CommSq (pointedSphereMap v) (∂Δ[n + 2]).ι f r.map := ⟨by
    refine boundary.hom_ext fun j ↦ ?_
    induction j using Fin.lastCases with
    | last =>
      rw [← Category.assoc, hv, ← Category.assoc, boundary.ι_ι, ← Fin.succ_last, r.δ_succ_map]
      rfl
    | cast j =>
      rw [← Category.assoc, hv', ← Category.assoc, boundary.ι_ι, SSet.const_comp, h]
      induction j using Fin.lastCases with
      | last => exact r.δ_castSucc_map.symm
      | cast j => exact (r.δ_map_of_lt _ (Fin.castSucc_lt_castSucc_iff.2
          (Fin.castSucc_lt_last j))).symm⟩
  have hl (j) : stdSimplex.δ j ≫ sq.lift = boundary.ι j ≫ pointedSphereMap v := by
    rw [← boundary.ι_ι, Category.assoc, sq.fac_left]
  refine (mk_eq_mk_of_relStruct (p := .const) (q := p) ⟨sq.lift, ?_, ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩).symm
  · rw [hl, hv']
    rfl
  · rw [Fin.succ_last, hl, hv]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (hj.trans (Fin.castSucc_lt_last _)).ne
    rw [hl, hv']
  · rw [Fin.succ_last] at hj
    exact ((Fin.le_last j).not_gt hj).elim

end SimplicialHomotopyGroup

end

end HigherToposTheory
