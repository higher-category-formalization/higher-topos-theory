module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Replacing a corner of a square by an equivalent object

Let `σ` be a square with corners `x`, `a`, `b`, `c` in an ∞-category and let `t : b ⟶ b'` be an
equivalence. By `IsSquareWithSides.exists_replace_corner` there is a square which is homotopic to
`σ`, has the same two sides from `x` to `a` and from `a` to `c`, and has as side from `x` to `b'` a
given composite of the side from `x` to `b` with `t`. In particular the new square is a pushout
square if and only if `σ` is one.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open SliceClassification

variable {C : SSet.{u}}

private theorem arrowVertexEdge_edge_of_eq (Q : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hv : SSet.yonedaEquiv.symm v = SSet.const i ≫ Q) :
    (arrowVertexEdge v).edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const i) ≫ uncurry Q) := by
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (SSet.yonedaEquiv.symm v)) = _
  rw [hv, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]

private theorem arrowVertex_ext {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (h : (arrowVertexEdge v).edge = (arrowVertexEdge w).edge) : v = w := by
  rw [arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq] at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

/-- The sides of the square of an edge of `Fun(Δ¹, C)`. -/
private theorem isSquareWithSides_uncurry {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : Edge v w) {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (hxa : xa.edge = (arrowVertexEdge v).edge)
    (hxb : xb.edge = (F.map (arrowEndpoint C 0)).edge)
    (hac : ac.edge = (F.map (arrowEndpoint C 1)).edge)
    (hbc : bc.edge = (arrowVertexEdge w).edge) :
    IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm F.edge)) xa xb ac bc := by
  have hside (i : Fin 2) : SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm F.edge) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact comp_evalAtVertex _ _
  constructor
  · rw [hxa, arrowVertexEdge_edge_of_eq (SSet.yonedaEquiv.symm F.edge)
      (stdSimplex.obj₀Equiv.symm 0), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_one_eq_const, ← F.δ_one_yonedaEquiv_symm]
  · rw [hxb, hside]
  · rw [hac, hside]
  · rw [hbc, arrowVertexEdge_edge_of_eq (SSet.yonedaEquiv.symm F.edge)
      (stdSimplex.obj₀Equiv.symm 1), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_zero_eq_const, ← F.δ_zero_yonedaEquiv_symm]

/-- A square is the square of an edge of `Fun(Δ¹, C)` between two of its sides. -/
private theorem exists_edge_of_square {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hv : xa.edge = (arrowVertexEdge v).edge) (hw : bc.edge = (arrowVertexEdge w).edge) :
    ∃ F : Edge v w, SSet.yonedaEquiv.symm F.edge = curry s ∧
      xb.edge = (F.map (arrowEndpoint C 0)).edge ∧ ac.edge = (F.map (arrowEndpoint C 1)).edge := by
  have hvert (i : Fin 2) (j : Fin 2) (hj : (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i)) {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      {y z : C _⦋0⦌} {e : Edge y z} (he : SSet.yonedaEquiv.symm e.edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s)
      (hv : e.edge = (arrowVertexEdge v).edge) :
      SimplicialObject.δ ((ihom (Δ[1] : SSet.{u})).obj C) j (SSet.yonedaEquiv (curry s)) = v := by
    apply arrowVertex_ext
    rw [← hv, arrowVertexEdge_edge_of_eq (curry s) (stdSimplex.obj₀Equiv.symm i), uncurry_curry,
      ← he, Equiv.apply_symm_apply]
    rw [← hj, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  let F : Edge v w := Edge.mk (SSet.yonedaEquiv (curry s))
    (hvert 0 1 stdSimplex.δ_one_eq_const h.left hv)
    (hvert 1 0 stdSimplex.δ_zero_eq_const h.right hw)
  have hF : SSet.yonedaEquiv.symm F.edge = curry s := Equiv.symm_apply_apply _ _
  have h' := isSquareWithSides_uncurry F (xa := arrowVertexEdge v) (bc := arrowVertexEdge w)
    (xb := F.map (arrowEndpoint C 0)) (ac := F.map (arrowEndpoint C 1)) rfl rfl rfl rfl
  rw [hF, uncurry_curry] at h'
  exact ⟨F, hF, SSet.yonedaEquiv.symm.injective (h.top.trans h'.top.symm),
    SSet.yonedaEquiv.symm.injective (h.bottom.trans h'.bottom.symm)⟩

private theorem arrowVertexEdge_functionSpaceVertexEquiv (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (arrowVertexEdge (functionSpaceVertexEquiv _ C f)).edge = SSet.yonedaEquiv f := by
  have h : functionSpaceVertexEquiv _ C f =
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      rightUnitor_hom, whiskerLeft_fst_assoc]
  rw [arrowVertexEdge_edge_eq, h, arrowVertexEquiv_yonedaEquiv_curry, lift_fst_assoc,
    Category.id_comp]

private theorem exists_arrowVertex {x a : C _⦋0⦌} (e : Edge x a) :
    ∃ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌, e.edge = (arrowVertexEdge v).edge :=
  ⟨functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm e.edge), by
    rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply]⟩

private theorem isIso_of_edge_eq_id [C.Quasicategory] {x y z : C _⦋0⦌} {f : Edge x y}
    (h : (Edge.id z).edge = f.edge) : IsIso (homMk f) :=
  isIso_homMk_of_edge_eq (Edge.id z) f h (by rw [HomotopyCategory.homMk_id]; infer_instance)

private theorem homMk_comp_of_edge_eq_id {x y z a : C _⦋0⦌} {d : Edge x y} {f : Edge x a}
    {g : Edge y a} (h : (Edge.id z).edge = d.edge) (hfg : f.edge = g.edge) :
    homMk d ≫ homMk g = homMk f := by
  obtain rfl : z = x := by rw [← (Edge.id z).src_eq, h, d.src_eq]
  obtain rfl : z = y := by rw [← (Edge.id z).tgt_eq, h, d.tgt_eq]
  rw [← Edge.ext h, HomotopyCategory.homMk_id, Category.id_comp, Edge.ext hfg]

/-- A commutative triangle between edges `F` and `F'` whose third side is an equivalence `G` shows
that `F` and `F'` are equivalent as functors on `Δ¹`. -/
private theorem areHomotopic_of_homMk_comp_eq [C.Quasicategory] {v v' w : C _⦋0⦌} {F : Edge v w}
    {G : Edge v v'} {F' : Edge v' w} (hG : IsIso (homMk G)) (h : homMk G ≫ homMk F' = homMk F) :
    AreHomotopic (SSet.yonedaEquiv.symm F.edge) (SSet.yonedaEquiv.symm F'.edge) := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  obtain ⟨t, ht⟩ := exists_square_of_comp_eq F G (Edge.id w) F'
    (by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  obtain ⟨K, -, hK₀, hK₁⟩ := exists_edge_of_square ht
    (v := functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm F.edge))
    (w := functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm F'.edge))
    (by rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply])
    (by rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply])
  have hK : IsIso (homMk K) := isIso_arrowHom _
    (isIso_homMk_of_edge_eq G (K.map (arrowEndpoint C 0)) hK₀ hG)
    (isIso_of_edge_eq_id (f := K.map (arrowEndpoint C 1)) hK₁)
  refine ⟨?_⟩
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact @asIso _ _ _ _ (homMk K) hK

private theorem homMk_comp_congr {x y z x' y' z' : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} {f' : Edge x' y'} {g' : Edge y' z'} {h' : Edge x' z'} (hf : f.edge = f'.edge)
    (hg : g.edge = g'.edge) (hh : h.edge = h'.edge) (w : homMk f ≫ homMk g = homMk h) :
    homMk f' ≫ homMk g' = homMk h' := by
  obtain rfl : x = x' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : z = z' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  rwa [← Edge.ext hf, ← Edge.ext hg, ← Edge.ext hh]

private theorem innerFibration_arrowEndpoint_zero [C.Quasicategory] :
    InnerFibration (arrowEndpoint C 0) := by
  rw [← show arrowEndpoints C ≫ fst C C = arrowEndpoint C 0 from lift_fst _ _, innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_arrowEndpoints C))
    (by
      rw [← braiding_hom_snd]
      exact SSet.innerFibrations.comp_mem _ _ (SSet.innerFibrations.of_isIso _)
        ((innerFibration_iff _).1 (innerFibration_snd C C)))

/-- Equivalent families of arrows give equivalent squares. -/
private theorem areHomotopic_uncurry {T X Z : SSet.{u}} [Z.Quasicategory] {f g : X ⟶ (ihom T).obj Z}
    (h : AreHomotopic f g) : AreHomotopic (uncurry f) (uncurry g) := by
  have := functorSimplicialSet_quasicategory T Z
  have := coherentIso_kanComplex.{u}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom (C := (ihom T).obj Z)
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  have key (x : coherentIso.{u} _⦋0⦌) {k : X ⟶ (ihom T).obj Z}
      (hk : lift (𝟙 X) (SSet.const x) ≫ H = k) :
      lift (𝟙 (T ⊗ X)) (SSet.const x) ≫ (α_ T X coherentIso).hom ≫ uncurry H = uncurry k := by
    rw [← hk, uncurry_natural_left, ← Category.assoc]
    refine congrArg (· ≫ uncurry H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨(α_ T X coherentIso).hom ≫ uncurry H, key _ h₀, key _ h₁⟩

/-- **Replacing a corner.** Let `s` be a square with sides `xa`, `xb`, `ac`, `bc`, let `e : b ⟶ b'`
be an equivalence and let `xb'` be a composite of `xb` and `e`. Then `s` is equivalent to a square
with the same sides `xa` and `ac`, with the side `xb'` and with a side `bc' : b' ⟶ c` whose
composite with `e` is `bc`. -/
theorem IsSquareWithSides.exists_replace_corner [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c b' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) {e : Edge b b'}
    (he : IsIso (homMk e)) {xb' : Edge x b'} (hxb : homMk xb ≫ homMk e = homMk xb') :
    ∃ (s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (bc' : Edge b' c), AreHomotopic s s' ∧
      IsSquareWithSides s' xa xb' ac bc' ∧ homMk e ≫ homMk bc' = homMk bc := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  obtain ⟨v, hv⟩ := exists_arrowVertex xb
  obtain ⟨v', hv'⟩ := exists_arrowVertex xb'
  obtain ⟨w, hw⟩ := exists_arrowVertex ac
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_edge_of_square h.swapSelfProduct hv hw
  obtain ⟨t, ht⟩ := exists_square_of_comp_eq xb (Edge.id x) e xb'
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, hxb])
  obtain ⟨G, -, hG₀, hG₁⟩ := exists_edge_of_square ht hv hv'
  have hG : IsIso (homMk G) := isIso_arrowHom _
    (isIso_of_edge_eq_id (f := G.map (arrowEndpoint C 0)) hG₀)
    (isIso_homMk_of_edge_eq e (G.map (arrowEndpoint C 1)) hG₁ he)
  obtain ⟨F₀, hF₀'⟩ := exists_homMk_eq (inv (homMk G) ≫ homMk F)
  have hx : x = (arrowEndpoint C 0).app (op ⦋0⦌) v' := by
    rw [← xb'.src_eq, hv', (arrowVertexEdge v').src_eq]
  have ha : a = (arrowEndpoint C 0).app (op ⦋0⦌) w := by
    rw [← ac.src_eq, hw, (arrowVertexEdge w).src_eq]
  have := innerFibration_arrowEndpoint_zero (C := C)
  have hGF₀ : homMk G ≫ homMk F₀ = homMk F := by rw [hF₀', IsIso.hom_inv_id_assoc]
  obtain ⟨F', hF', hF'₀⟩ := exists_edge_map_eq (arrowEndpoint C 0) F₀ (xa.ofEq hx ha) (by
    have h₁ : homMk (G.map (arrowEndpoint C 0)) ≫ homMk (xa.ofEq hx ha) =
        homMk (F.map (arrowEndpoint C 0)) := homMk_comp_of_edge_eq_id hG₀ hF₀.symm
    have h₂ := congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hGF₀
    rw [Functor.map_comp] at h₂
    have : IsIso (homMk (G.map (arrowEndpoint C 0))) := isIso_of_edge_eq_id hG₀
    exact (cancel_epi (homMk (G.map (arrowEndpoint C 0)))).1 (h₁.trans h₂.symm))
  have hb' : (arrowEndpoint C 1).app (op ⦋0⦌) v' = b' := by
    rw [← xb'.tgt_eq, hv', (arrowVertexEdge v').tgt_eq]
  have hc : (arrowEndpoint C 1).app (op ⦋0⦌) w = c := by
    rw [← ac.tgt_eq, hw, (arrowVertexEdge w).tgt_eq]
  have hs := isSquareWithSides_uncurry F' (xa := xb') (xb := xa)
    (ac := (F'.map (arrowEndpoint C 1)).ofEq hb' hc) (bc := ac) hv'
    (congrArg Edge.edge hF'₀).symm rfl hw
  have hGF' : homMk G ≫ homMk F' = homMk F := by rw [hF', hGF₀]
  refine ⟨_, _, ?_, hs.swapSelfProduct, ?_⟩
  · have h' := (areHomotopic_uncurry (areHomotopic_of_homMk_comp_eq hG hGF')).comp_left
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
    rwa [hF, uncurry_curry, SymmetricCategory.symmetry_assoc] at h'
  · have h' := congrArg (mapHomotopyCategory (arrowEndpoint C 1)).map hGF'
    rw [Functor.map_comp] at h'
    exact homMk_comp_congr (f := G.map (arrowEndpoint C 1)) (g := F'.map (arrowEndpoint C 1))
      (h := F.map (arrowEndpoint C 1)) hG₁.symm rfl hF₁.symm h'

end HigherToposTheory
