module

public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import Mathlib.CategoryTheory.Limits.Final
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter2.NCategories
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! A cofinal simplicial map into a quasicategory gives a final functor on
ordinary homotopy categories. The comparison of comma objects only needs to
be surjective on vertices. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

private theorem nerveUnit_vertex_cancel {A : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ A}
    (h : a ≫ nerveAdjunction.unit.app A = b ≫ nerveAdjunction.unit.app A) : a = b := by
  apply SSet.yonedaEquiv.injective
  apply (bijective_nerveAdjunction_unit_zero A).injective
  have hh := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hh
  exact hh

private theorem nerveUnit_lift_edge {B : SSet.{u}} [B.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve B.HomotopyCategory) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ B, l ≫ nerveAdjunction.unit.app B = e := by
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  obtain ⟨g, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  refine ⟨SSet.yonedaEquiv.symm g.edge, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hEdge : (nerveAdjunction.unit.app B).app (op ⦋1⦌) g.edge =
      ComposableArrows.mk₁ (HomotopyCategory.homMk g) :=
    (nerveAdjunction_unit_edge _).trans (ComposableArrows.arrowEquiv.injective
      (Truncated.HomotopyCategory.congr_arrowMk_homMk (Edge.mk' g.edge).toTruncated
        g.toTruncated rfl))
  exact hEdge.trans hf.symm

private theorem connected_of_contractible_vertex_cover {A : SSet.{u}} {C : Type u} [SmallCategory C]
    (hA : IsWeaklyContractible A) (f : A ⟶ nerve C)
    (hf : Function.Surjective (f.app (op ⦋0⦌))) : IsConnected C := by
  have hpt : Subsingleton ((Δ[0] : SSet.{u}).π₀) := by
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := π₀.mk_surjective y
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective
      ((Fin.eq_zero (stdSimplex.obj₀Equiv x)).trans (Fin.eq_zero (stdSimplex.obj₀Equiv y)).symm))
  let q := stdSimplex.isTerminalObj₀.from A
  have hq : Function.Bijective (mapπ₀ q) :=
    (isIso_iff_bijective (π₀Functor.map q)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (simplicialGeometricWeakEquivalences_of_isWeaklyContractible q hA
          (isWeaklyContractible_stdSimplex ⦋0⦌)))
  -- Surjectivity on components also supplies an actual vertex of the cover.
  obtain ⟨z, -⟩ := hq.surjective (π₀.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  obtain ⟨a₀, -⟩ := π₀.mk_surjective z
  let : Nonempty C := ⟨nerveEquiv (f.app (op ⦋0⦌) a₀)⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro Z g hg x y
  let v (a : A _⦋0⦌) := g (nerveEquiv (f.app (op ⦋0⦌) a))
  have hv ⦃a b : A _⦋0⦌⦄ (e : A.Edge a b) : v a = v b := by
    let e' := e.map f
    obtain ⟨c, d, r, hr⟩ := ComposableArrows.mk₁_surjective e'.edge
    have h₀ : nerveEquiv (f.app (op ⦋0⦌) a) = c := by
      rw [← e'.src_eq, hr]
      rfl
    have h₁ : nerveEquiv (f.app (op ⦋0⦌) b) = d := by
      rw [← e'.tgt_eq, hr]
      rfl
    exact (congrArg g h₀).trans ((hg r).trans (congrArg g h₁).symm)
  obtain ⟨a, ha⟩ := hf (nerveVertex x)
  obtain ⟨b, hb⟩ := hf (nerveVertex y)
  have hp : π₀.mk a = π₀.mk b := hq.injective (hpt.elim _ _)
  have h : v a = v b := congrArg (π₀.lift v hv) hp
  change g (nerveEquiv (f.app (op ⦋0⦌) a)) = g (nerveEquiv (f.app (op ⦋0⦌) b)) at h
  rw [ha, hb] at h
  exact h

/-- The ordinary image of a simplicial cofinal map into a quasicategory is
final. Each object of the ordinary comma category lifts to a vertex of the
simplicial comma object by choosing an edge that represents its arrow. -/
theorem IsCofinal.final_mapHomotopyCategory {A B : SSet.{u}} [B.Quasicategory]
    {f : A ⟶ B} (hf : IsCofinal f) : (mapHomotopyCategory f).Final where
  out d := by
    let a : A ⟶ nerve A.HomotopyCategory := nerveAdjunction.unit.app A
    let b : B ⟶ nerve B.HomotopyCategory := nerveAdjunction.unit.app B
    let F := mapHomotopyCategory f
    let N := nerveMap F
    have hN : f ≫ b = a ≫ N := nerveAdjunction.unit.naturality f
    obtain ⟨x, hx⟩ := (bijective_nerveAdjunction_unit_zero B).surjective (nerveVertex d)
    let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
    let p' : (Δ[0] : SSet.{u}) ⟶ nerve B.HomotopyCategory := SSet.const (nerveVertex d)
    have hp : p ≫ b = p' := by
      change SSet.const x ≫ b = SSet.const (nerveVertex d)
      rw [SSet.const_comp]
      exact congrArg SSet.const hx
    let U := simplicialUndercategoryProjection p
    let V := simplicialUndercategoryProjection p'
    let c := simplicialUndercategoryChange p (𝟙 _) b (r := p') ((Category.id_comp _).trans hp)
    have hc : c ≫ V = U ≫ b := simplicialUndercategoryChange_projection _ _ _ _
    let m := pullback.lift (pullback.fst f U ≫ a) (pullback.snd f U ≫ c) (by
      rw [Category.assoc, ← hN, ← Category.assoc, pullback.condition,
        Category.assoc, ← hc, Category.assoc])
    have hm : Function.Surjective (m.app (op ⦋0⦌)) := by
      intro t
      let z : (Δ[0] : SSet.{u}) ⟶ pullback N V := SSet.yonedaEquiv.symm t
      let L := pullback.fst N V
      let R := pullback.snd N V
      obtain ⟨j, hj⟩ := (bijective_nerveAdjunction_unit_zero A).surjective
        (SSet.yonedaEquiv (z ≫ L))
      let j₀ : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm j
      have hj₀ : j₀ ≫ a = z ≫ L := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        change a.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm j)) = _
        rw [Equiv.apply_symm_apply]
        exact hj
      let s := simplicialUndercategoryHomEquiv p' Δ[0] (z ≫ R)
      let J := HigherToposTheory.simplicialJoinStdIso.{u} 0 0
      obtain ⟨k, hk⟩ := nerveUnit_lift_edge (J.inv ≫ s.val)
      change k ≫ b = J.inv ≫ s.val at hk
      have hkb : (J.hom ≫ k) ≫ b = s.val := by rw [Category.assoc, hk, Iso.hom_inv_id_assoc]
      have hleft : simplicialJoinInl _ _ ≫ J.hom ≫ k = p := by
        apply nerveUnit_vertex_cancel
        rw [Category.assoc, hkb, hp]
        exact s.property
      let r := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨J.hom ≫ k, hleft⟩
      have hr : r ≫ c = z ≫ R := by
        apply (simplicialUndercategoryHomEquiv p' Δ[0]).injective
        apply Subtype.ext
        rw [show c = simplicialUndercategoryChange p (𝟙 _) b
          ((Category.id_comp _).trans hp) from rfl, simplicialUndercategoryHomEquiv_change]
        dsimp only [r]
        rw [Equiv.apply_symm_apply]
        change simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 _) (𝟙 _)) ≫
          (J.hom ≫ k) ≫ b = s.val
        rw [show CategoryTheory.Prod.mkHom (𝟙 _) (𝟙 _) = 𝟙 (_, _) from rfl]
        have hi : simplicialJoinBifunctor.map (𝟙 (Δ[0], Δ[0])) = 𝟙 _ :=
          CategoryTheory.Functor.map_id simplicialJoinBifunctor _
        rw [hi, Category.id_comp, hkb]
      have w : j₀ ≫ f = r ≫ U := by
        apply nerveUnit_vertex_cancel
        change (j₀ ≫ f) ≫ b = (r ≫ U) ≫ b
        calc
          (j₀ ≫ f) ≫ b = (j₀ ≫ a) ≫ N := by simp only [Category.assoc, hN]
          _ = (z ≫ R) ≫ V := by rw [hj₀, Category.assoc, show L ≫ N = R ≫ V from pullback.condition,
            Category.assoc]
          _ = (r ≫ U) ≫ b := by rw [← hr, Category.assoc, hc, Category.assoc]
      let l := pullback.lift j₀ r w
      have hl : l ≫ m = z := by
        apply pullback.hom_ext
        · change (l ≫ m) ≫ L = z ≫ L
          dsimp only [m, l, L]
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hj₀]
        · change (l ≫ m) ≫ R = z ≫ R
          dsimp only [m, l, R]
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hr]
      exact ⟨SSet.yonedaEquiv l, (SSet.yonedaEquiv_comp l m).symm.trans
        ((congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _))⟩
    let e := nerveStructuredArrowIso F d
    exact connected_of_contractible_vertex_cover
      ((isCofinal_iff_isWeaklyContractible_pullback f).1 hf x) (m ≫ e.inv)
      ((ConcreteCategory.bijective_of_isIso (e.inv.app (op ⦋0⦌))).surjective.comp hm)

end HigherToposTheory
