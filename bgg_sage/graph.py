"""
GraphMixin: weak and strong Bruhat diagrams.
"""

from sage.all import QQ, vector


class GraphMixin:
    """Mixin for Bruhat graph construction."""

    def weak_bruhat_graph(self, side='L', upto=0):
        """Return the weak Bruhat graph edges and vertex labels."""
        return self.wbruhat(lr=side, upto=upto)

    def wbruhat(self, lr='L', upto=0):
        """Weak (left or right) Bruhat diagram.

        Returns (edges, labels) where labels is a dict mapping vertex index
        to string label.
        """
        r = self.rank
        udim = upto if upto > 0 else len(self.positive_roots)

        wlabel = [tuple()]
        old_weyl = [tuple()]
        edges = set()

        while len(wlabel[-1]) < udim and old_weyl:
            new_weyl = []
            for i_idx, w in enumerate(old_weyl):
                for j in self._index_set:
                    if lr == 'L':
                        ww = self.reduce_word((j,) + w)
                    else:
                        ww = self.reduce_word(w + (j,))
                    if len(ww) == len(w) + 1:
                        if ww not in new_weyl:
                            edges.add((
                                len(wlabel) - len(old_weyl) + i_idx,
                                len(wlabel) + len(new_weyl)
                            ))
                            new_weyl.append(ww)
                        else:
                            pos = new_weyl.index(ww)
                            edges.add((
                                len(wlabel) - len(old_weyl) + i_idx,
                                len(wlabel) + pos
                            ))
            wlabel.extend(new_weyl)
            old_weyl = new_weyl

        labels = {i: str(wlabel[i]) for i in range(len(wlabel))}
        return edges, labels

    def strong_bruhat_graph(self, upto=0):
        """Return the strong Bruhat/GKM graph edges, labels, and edge labels."""
        return self.sbruhat(upto=upto)

    def sbruhat(self, upto=0):
        """Strong Bruhat diagram (GKM graph).

        Returns (edges, labels, edge_labels).
        """
        r = self.rank
        B = self.B
        P = self.positive_roots
        udim = upto if upto > 0 else len(P)

        newvects = [vector(QQ, [QQ(0)] * self.dimr)]
        for idx in range(self.rank):
            newvects[0] += vector(QQ, self.fundamental_weights[idx])

        words = {0: [tuple()]}
        vects = list(newvects)

        for length in range(1, udim + 1):
            oldvects = newvects
            newvects = []
            newwords = []
            for j, v in enumerate(oldvects):
                for i in self._index_set:
                    if self.iprod(B[i], v) > 0:
                        vn = self.reflect(B[i], v)
                        if vn not in newvects:
                            newvects.append(vn)
                            w = self.reduce_word((i,) + words[length - 1][j])
                            newwords.append(w)
            if not newwords:
                break
            words[length] = newwords
            vects.extend(newvects)

        # Build lists for indexing
        reps = [tuple()]
        for d in range(1, udim + 1):
            if d in words:
                reps.extend(words[d])

        n = len(vects)
        edges = set()
        edge_labels = {}
        for j in range(n):
            for beta in P:
                if self.iprod(beta, vects[j]) > 0:
                    v_new = self.reflect(beta, vects[j])
                    try:
                        pos = vects.index(v_new)
                    except ValueError:
                        continue
                    ekey = (j, pos)
                    if ekey not in edge_labels:
                        edge_labels[ekey] = []
                    edge_labels[ekey].append(self.root_coords(beta))
                    edges.add(ekey)

        labels = {i: [i, reps[i]] for i in range(len(reps))}
        return edges, labels, edge_labels

    def has_descent(self, w, refsub_gen_set):
        """Check if w has descent in the reflection subgroup."""
        for ref in refsub_gen_set:
            ws = self.reduce_word(tuple(w) + tuple(ref))
            if len(ws) < len(w):
                return True
        return False

    def ref_reduce(self, w, refsub_gen_set):
        """Reduce word w.r.t. a reflection subgroup."""
        neww = tuple(w)
        is_min = False
        while not is_min:
            is_min = True
            for u in refsub_gen_set:
                v = self.reduce_word(neww + tuple(u))
                if len(v) < len(neww):
                    neww = v
                    is_min = False
        return neww

    def refbruhat(self, refsub_set, upto=0):
        """Strong Bruhat graph w.r.t. a reflection subgroup."""
        r = self.rank
        B = self.B
        P = self.positive_roots
        udim = upto if upto > 0 else len(P)

        # Convert roots to reflection words
        refsub_gen = set()
        for ref in refsub_set:
            ip = vector([QQ(0)] * self.dimr)
            for idx in range(self.rank):
                ip += vector(QQ, self.fundamental_weights[idx])
            v = self.reflect(ref, ip)
            w = self._vec2fc(v)
            refsub_gen.add(tuple(w))

        ip = vector([QQ(0)] * self.dimr)
        for idx in range(self.rank):
            ip += vector(QQ, self.fundamental_weights[idx])

        newvects = [ip]
        reps = [tuple()]
        vects = list(newvects)
        newreps = [tuple()]

        for length in range(1, udim + 1):
            oldvects = newvects
            oldreps = list(newreps)
            newvects = []
            newreps = []
            for jj, v in enumerate(oldvects):
                for i in self._index_set:
                    if self.iprod(B[i], v) > 0:
                        vn = self.reflect(B[i], v)
                        w = self.reduce_word((i,) + oldreps[jj])
                        if vn not in newvects:
                            if not self.has_descent(w, refsub_gen):
                                newreps.append(w)
                                newvects.append(vn)
            if not newreps:
                break
            reps.extend(newreps)
            vects.extend(newvects)

        n = len(vects)
        edges_set = set()
        edge_labels = {}
        for j in range(n):
            for ref_vec in P:
                if self.iprod(ref_vec, vects[j]) <= 0:
                    continue
                ip2 = vector([QQ(0)] * self.dimr)
                for idx in range(self.rank):
                    ip2 += vector(QQ, self.fundamental_weights[idx])
                w = self._vec2fc(self.reflect(ref_vec, ip2))
                w_red = self.ref_reduce(w, refsub_gen)
                try:
                    pos = reps.index(w_red)
                except ValueError:
                    continue
                if j < pos:
                    ekey = (j, pos)
                    if ekey not in edge_labels:
                        edge_labels[ekey] = []
                    edge_labels[ekey].append(self.root_coords(ref_vec))
                    edges_set.add(ekey)

        labels = {i: [i, reps[i]] for i in range(len(reps))}
        return edges_set, labels, edge_labels

    def reflection_bruhat_graph(self, reflection_subgroup_roots, upto=0):
        """Return the strong Bruhat graph modulo a reflection subgroup."""
        return self.refbruhat(reflection_subgroup_roots, upto=upto)
