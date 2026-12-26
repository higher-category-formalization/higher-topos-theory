module

public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion

/-!
# Transport along the representing path of a Verdier basepoint

In DHI, Theorem 8.6(a,c), a map on a hypercover represents a global vertex
of the replacement by a specified simplicial homotopy. Restrict the entire
prism along each refinement to transport from the replacement of the
chosen local point to the restriction of the original global point.
-/

public section

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierClasses

open SimplicialHomotopyGroup

universe u

noncomputable section


/-- Evaluate a vertex of the actual path space at a specified endpoint. -/
abbrev pathEnd {Y : SSet.{u}} (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) (i : Fin 2) :
    Y _⦋0⦌ :=
  (evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y).app (op ⦋0⦌) d

/-- View the given edge as a vertex of the actual cotensor by the interval. -/
def pointPathVertex {Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Y) :
    ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ e))

/-- The cotensor vertex has the given edge's actual endpoints. -/
theorem pathEnd_pointPathVertex {Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) :
    pathEnd (pointPathVertex e) i = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  rw [pathEnd, pointPathVertex, ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry,
    ← Category.assoc, lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]

theorem pathEnd_natural {Y Z : SSet.{u}} (f : Y ⟶ Z)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) (i : Fin 2) :
    f.app (op ⦋0⦌) (pathEnd d i) = pathEnd (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) d) i :=
  (congrArg (fun g : (ihom (Δ[1] : SSet.{u})).obj Y ⟶ Z => g.app (op ⦋0⦌) d)
    (ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) f)).symm

private def pathEvaluation {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) (i : Fin 2) :
    SimplicialHomotopyGroup ((ihom (Δ[1] : SSet.{u})).obj Y) (n + 1) d ≃
      SimplicialHomotopyGroup Y (n + 1) (pathEnd d i) := by
  let k : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  refine Equiv.ofBijective (map (evalAtVertex k Y) (pathEnd d i) rfl)
    (map_bijective_of_trivialKanFibrations ?_ _ rfl)
  exact intervalEvaluation_trivialKanFibration Y k

private theorem pathEvaluation_natural {Y Z : SSet.{u}} [Y.KanComplex] [Z.KanComplex]
    (n : ℕ) (f : Y ⟶ Z) (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) (i : Fin 2)
    (x : SimplicialHomotopyGroup ((ihom (Δ[1] : SSet.{u})).obj Y) (n + 1) d) :
    map f _ (pathEnd_natural f d i) (pathEvaluation n d i x) =
      pathEvaluation n (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) d) i
        (map ((ihom (Δ[1] : SSet.{u})).map f) _ rfl x) := by
  let k : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  change map f _ (pathEnd_natural f d i) (map (evalAtVertex k Y) _ rfl x) =
    map (evalAtVertex k Z) _ rfl (map ((ihom (Δ[1] : SSet.{u})).map f) _ rfl x)
  rw [← map_comp, ← map_comp]
  have eqMaps {g h : (ihom (Δ[1] : SSet.{u})).obj Y ⟶ Z} (e : g = h) {z : Z _⦋0⦌}
      (hg : g.app (op ⦋0⦌) d = z) (hh : h.app (op ⦋0⦌) d = z) :
      map g z hg x = map h z hh x := by
    subst h
    rfl
  exact eqMaps (ihom_map_comp_evalAtVertex k f).symm _ _

/-- Transport through the two evaluations of the original Kan path complex. -/
def pointPathTransport {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) :
    SimplicialHomotopyGroup Y (n + 1) (pathEnd d 0) ≃
      SimplicialHomotopyGroup Y (n + 1) (pathEnd d 1) :=
  (pathEvaluation n d 0).symm.trans (pathEvaluation n d 1)

/-- Transport along a specified path commutes with maps of Kan complexes. -/
theorem pointPathTransport_natural {Y Z : SSet.{u}} [Y.KanComplex] [Z.KanComplex]
    (n : ℕ) (f : Y ⟶ Z) (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌)
    (x : SimplicialHomotopyGroup Y (n + 1) (pathEnd d 0)) :
    pointPathTransport n (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) d)
      (map f _ (pathEnd_natural f d 0) x) =
        map f _ (pathEnd_natural f d 1) (pointPathTransport n d x) := by
  let x' := (pathEvaluation n d 0).symm x
  have h₀ := pathEvaluation_natural n f d 0 x'
  have hx : pathEvaluation n d 0 x' = x := (pathEvaluation n d 0).apply_symm_apply x
  rw [hx, ← Equiv.symm_apply_eq] at h₀
  change pathEvaluation n _ 1 ((pathEvaluation n _ 0).symm _) =
    map f _ (pathEnd_natural f d 1) (pathEvaluation n d 1 x')
  rw [h₀]
  exact (pathEvaluation_natural n f d 1 x').symm

variable {C : Type u} [Category.{u} C] {U V B G : Cᵒᵖ ⥤ SSet.{u}}

/-- An original presheaf prism transposes to the path in the original coefficient mapping space. -/
def pointPathOfPrism (H : presheafTensor V (Δ[1] : SSet.{u}) ⟶ G) :
    ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V G)) _⦋0⦌ :=
  pointPathVertex ((simplicialPresheafMappingHomEquiv _ _ _).symm H)

/-- The endpoints in the coefficient mapping space are the restrictions of
the given original prism to the two inclusions of the point. -/
theorem pathEnd_pointPathOfPrism (H : presheafTensor V (Δ[1] : SSet.{u}) ⟶ G) (i : Fin 2) :
    pathEnd (pointPathOfPrism H) i =
      presheafTensorMapRight V (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
  let E := simplicialPresheafMappingHomEquiv V G (Δ[1] : SSet.{u})
  let k : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm i)
  rw [pointPathOfPrism, pathEnd_pointPathVertex]
  have e := simplicialPresheafMappingHomEquiv_parameter k (E.symm H)
  rw [Equiv.apply_symm_apply] at e
  rw [← e]
  rfl

/-- Transposing a restricted prism gives the restriction of the original path. -/
theorem pointPathOfPrism_precomp (q : U ⟶ V) (H : presheafTensor V (Δ[1] : SSet.{u}) ⟶ G) :
    pointPathOfPrism (presheafTensorMapLeft q (Δ[1] : SSet.{u}) ≫ H) =
      ((ihom (Δ[1] : SSet.{u})).map (simplicialPresheafMappingPrecomp G q)).app (op ⦋0⦌)
        (pointPathOfPrism H) := by
  have h := simplicialPresheafMappingHomEquiv_precomp q
    ((simplicialPresheafMappingHomEquiv V G (Δ[1] : SSet.{u})).symm H)
  rw [Equiv.apply_symm_apply] at h
  rw [pointPathOfPrism, ← h, Equiv.symm_apply_apply, pointPathOfPrism, pointPathVertex,
    pointPathVertex, ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [← curry_natural_right, Category.assoc]

/-- If a prism ends at the restriction of a global vertex along the original
augmentation, its pullback ends at the restriction along the refined augmentation. -/
theorem pathEnd_restrictedPrism_global (q : U ⟶ V) (a : V ⟶ B) (b : U ⟶ B)
    (e : q ≫ a = b) (p : simplicialPresheafMappingSpace B G _⦋0⦌)
    (H : presheafTensor V (Δ[1] : SSet.{u}) ⟶ G)
    (h : pathEnd (pointPathOfPrism H) 1 =
      (simplicialPresheafMappingPrecomp G a).app (op ⦋0⦌) p) :
    pathEnd (pointPathOfPrism (presheafTensorMapLeft q (Δ[1] : SSet.{u}) ≫ H)) 1 =
      (simplicialPresheafMappingPrecomp G b).app (op ⦋0⦌) p := by
  rw [pointPathOfPrism_precomp, ← pathEnd_natural, h]
  have hcomp : simplicialPresheafMappingPrecomp G a ≫ simplicialPresheafMappingPrecomp G q =
      simplicialPresheafMappingPrecomp G b := by
    rw [← simplicialPresheafMappingPrecomp_comp, e]
  exact congrArg (fun f => f.app (op ⦋0⦌) p) hcomp

end

end HigherToposTheory.VerdierClasses
